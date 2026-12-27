-- SPDX-License-Identifier: MIT
import LeanBoot.BootOrder.Refinement

/-!
# What to boot: the core keeps its promises

`choose` is what the firmware does with the linked call: it asks what to try next, tries that, and
asks again.
-/

namespace LeanBoot.Core.BootOrder

open LeanBoot.BootOrder
open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Spec.BootOrder (settings walk mostDisks)

variable {n d w : UInt64}

/-! ## The boot manager -/

/-- Settings that two variables and a count can say. No other ones exist. -/
def Fits (s : Settings) : Prop :=
  (∀ x ∈ s.next, x < 65536) ∧ (∀ x ∈ s.order, x < 65536) ∧ 2 * s.order.length < 2 ^ 64 ∧ s.disks ≤ mostDisks

/-- Byte `i` of some numbers of 16 bits. -/
def halves (l : List Nat) (i : Nat) : UInt8 := .ofNat (l.getD (i / 2) 0 / 256 ^ (i % 2))

theorem halves_eq {l : List Nat} (h : ∀ x ∈ l, x < 65536) {k i : Nat} (hk : 2 * l.length = k)
    (hi : i < l.length) : (bytes k (halves l)).little (2 * i) 2 = l[i] := by
  have lt := h _ (List.getElem_mem hi)
  simp only [Bytes.little, bytes]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  unfold halves
  rw [show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, show 2 * i % 2 = 0 by omega,
    show (2 * i + 1) % 2 = 1 by omega]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    UInt8.toNat_ofNat']
  omega

/-- The numbers and bytes that say these settings. -/
def sizesOf (s : Settings) : Sizes :=
  ⟨if s.next.isSome then 2 else 0, .ofNat (2 * s.order.length), 32, by decide⟩

open Classical in
/-- What the firmware tries: it asks the linked call what comes next, until something starts a program
that does not return or nothing is left. -/
noncomputable def choose (s : Settings) (boots : Nat → Bool) : List Attempt × Ending :=
  walk (fun i =>
    if Fits s ∧ i < 2 ^ 64 then
      chooser.running (sizesOf s)
        (halves s.next.toList, halves s.order, fun _ => 0, .ofNat s.disks, .ofNat i)
    else s.attempts[i]?) boots (s.attempts.length + 1) 0

theorem asks_right (s : Settings) (i : Nat) (f : Fits s ∧ i < 2 ^ 64) :
    chooser.running (sizesOf s)
      (halves s.next.toList, halves s.order, fun _ => 0, .ofNat s.disks, .ofNat i) = s.attempts[i]? := by
  obtain ⟨⟨f1, f2, f3, f4⟩, f5⟩ := f
  have f4' : s.disks ≤ 2 ^ 32 := f4
  have e : ∀ x : Nat, x < 2 ^ 64 → (UInt64.ofNat x).toNat = x := fun x h => by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  rw [chooser_equal]
  show (settings (bytes (sizesOf s).next.toNat _) (bytes (UInt64.ofNat _).toNat _)
    (UInt64.ofNat _).toNat).attempts[(UInt64.ofNat i).toNat]? = _
  rw [e _ f3, e _ f5, e _ (by omega)]
  suffices h : settings (bytes (sizesOf s).next.toNat (halves s.next.toList))
      (bytes (2 * s.order.length) (halves s.order)) s.disks = s by rw [h]
  obtain ⟨next, order, disks⟩ := s
  unfold settings
  simp only [Settings.mk.injEq]
  refine ⟨?_, ?_, Nat.min_eq_left f4⟩
  · cases next with
    | none => rfl
    | some x =>
      have := halves_eq (l := [x]) (k := 2) (i := 0) (by simpa using f1 x rfl) rfl (by simp)
      exact (ite_eq_left (rfl : (2 : Nat) = 2)).trans (congrArg some this)
  · refine List.ext_getElem (by simp [bytes]) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact halves_eq f2 rfl h2

/-- What the walk promises, from thing `i` on. -/
theorem walk_right {l : List Attempt} {at_ : Nat → Option Attempt} (h : ∀ i, at_ i = l[i]?)
    (boots : Nat → Bool) : ∀ most i, l.length < most + i → i ≤ l.length →
    let r := walk at_ boots most i
    r.1 <+: l.drop i ∧
      (∀ a, r.2 = .booted a → r.1.getLast? = some a ∧ boots (i + r.1.length - 1) = true ∧
        r.1 ≠ [] ∧ ∀ j, i ≤ j → j < i + r.1.length - 1 → boots j = false) ∧
      (r.2 = .nothingBoots → r.1 = l.drop i ∧ ∀ j, i ≤ j → j < l.length → boots j = false) := by
  intro most
  induction most with
  | zero => intro i h1 h2; omega
  | succ most ih =>
    intro i h1 h2
    unfold walk
    rw [h i]
    by_cases c : i < l.length
    · rw [List.getElem?_eq_getElem c, List.drop_eq_getElem_cons c]
      dsimp only
      by_cases b : boots i = true
      · rw [ite_eq_left b]
        refine ⟨⟨_, rfl⟩, fun a e => ?_, fun e => (nomatch e)⟩
        cases e
        exact ⟨rfl, b, by simp, fun j h1 h2 => by simp at h2; omega⟩
      · rw [ite_eq_right b]
        have b : boots i = false := by simpa using b
        obtain ⟨p, q, r⟩ := ih (i + 1) (by omega) (by omega)
        generalize walk at_ boots most (i + 1) = x at p q r
        refine ⟨List.cons_prefix_cons.mpr ⟨rfl, p⟩, fun a e => ?_, fun e => ?_⟩
        · obtain ⟨q1, q2, q3, q4⟩ := q a e
          have pos : 0 < x.1.length := List.length_pos_iff.mpr q3
          refine ⟨by rw [List.getLast?_cons_of_ne_nil q3]; exact q1, ?_, by simp, fun j h1 h2 => ?_⟩
          · rw [← q2]; congr 1; simp only [List.length_cons]; omega
          · simp only [List.length_cons] at h2
            by_cases z : j = i
            · rw [z, b]
            · exact q4 j (by omega) (by omega)
        · obtain ⟨r1, r2⟩ := r e
          refine ⟨by simp [r1], fun j h1 h2 => ?_⟩
          by_cases z : j = i
          · rw [z, b]
          · exact r2 j (by omega) h2
    · rw [List.getElem?_eq_none (by omega), List.drop_eq_nil_of_le (by omega)]
      exact ⟨by simp, fun _ e => (nomatch e), fun _ => ⟨rfl, fun j h1 h2 => by omega⟩⟩

theorem choose_kept : LeanBoot.BootOrder.Promise choose := by
  classical
  have w := fun (s : Settings) (boots : Nat → Bool) => walk_right (l := s.attempts)
    (at_ := fun i => if Fits s ∧ i < 2 ^ 64 then
      chooser.running (sizesOf s)
        (halves s.next.toList, halves s.order, fun _ => 0, .ofNat s.disks, .ofNat i)
      else s.attempts[i]?) (fun i => by
        by_cases f : Fits s ∧ i < 2 ^ 64
        · exact (ite_eq_left f).trans (asks_right s i f)
        · exact ite_eq_right f) boots (s.attempts.length + 1) 0 (by omega) (by omega)
  refine ⟨fun s boots => ?_, fun s boots a e => ?_, fun s boots e => ?_⟩
  · exact (w s boots).1
  · obtain ⟨q1, q2, -, q4⟩ := (w s boots).2.1 a e
    rw [Nat.zero_add] at q2 q4
    exact ⟨q1, q2, fun i hi => q4 i (Nat.zero_le _) hi⟩
  · obtain ⟨r1, r2⟩ := (w s boots).2.2 e
    exact ⟨r1, fun i hi => r2 i (Nat.zero_le _) hi⟩

end LeanBoot.Core.BootOrder

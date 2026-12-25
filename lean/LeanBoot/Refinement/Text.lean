-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Text
import LeanBoot.Spec.DeviceTree

/-!
# Reading bytes: what the core's words mean

Each load, number and comparison of the running code gives what the same bytes mean in
`LeanBoot.Bytes`.
-/

namespace LeanBoot.Core

open LeanBoot.Spec.DeviceTree

variable {n : UInt64} (t : Input n)

/-- The input as the promises see it. -/
noncomputable def Input.view : Bytes := ⟨n.toNat, fun i => t.bytes.getD i 0⟩

theorem at_eq (i : UInt64) : (t.at i).toNat = (t.view.byte i.toNat).toNat := by
  unfold Input.at Input.view
  split
  next h =>
    have h' : i.toNat < t.bytes.size := by rw [t.sized]; exact UInt64.lt_iff_toNat_lt.mp h
    simp [Input.get, Array.getD, h']
  next h =>
    have h' : ¬ i.toNat < t.bytes.size := by
      rw [t.sized]; exact fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
    simp [Array.getD, h']

theorem at_zero (i : UInt64) : t.at i = 0 ↔ t.view.byte i.toNat = 0 := by
  rw [← UInt64.toNat_inj, at_eq, ← UInt8.toNat_inj]; simp

theorem big_lt (b : Bytes) (p k : Nat) : b.big p k < 256 ^ k := by
  induction k with
  | zero => simp [Bytes.big]
  | succ k ih =>
    have := (b.byte (p + k)).toNat_lt
    simp only [Bytes.big, Nat.pow_succ]
    omega

theorem big4_lt (b : Bytes) (p : Nat) : b.big p 4 < 4294967296 := big_lt b p 4

theorem big8 (b : Bytes) (p : Nat) : b.big p 8 = b.big p 4 * 4294967296 + b.big (p + 4) 4 := by
  simp only [Bytes.big, Nat.add_assoc, Nat.reduceAdd]
  omega

theorem cell_eq (i : UInt64) (h : i.toNat + 4 ≤ n.toNat) :
    (t.cell i).toNat = t.view.big i.toNat 4 := by
  have hn := n.toNat_lt
  have c : 4 ≤ n ∧ i ≤ n - 4 := by
    simp only [UInt64.le_iff_toNat_le, UInt64.toNat_sub, UInt64.toNat_ofNat]
    omega
  have g : ∀ j : UInt64, ∀ hj, (t.get j hj).toNat = (t.view.byte j.toNat).toNat := by
    intro j hj
    have := at_eq t j
    rwa [Input.at, dite_eq_left (UInt64.lt_iff_toNat_lt.mpr hj)] at this
  have e1 : (i + 1).toNat = i.toNat + 1 := by simp; omega
  have e2 : (i + 2).toNat = i.toNat + 2 := by simp; omega
  have e3 : (i + 3).toNat = i.toNat + 3 := by simp; omega
  have b0 := (t.view.byte i.toNat).toNat_lt
  have b1 := (t.view.byte (i.toNat + 1)).toNat_lt
  have b2 := (t.view.byte (i.toNat + 2)).toNat_lt
  have b3 := (t.view.byte (i.toNat + 3)).toNat_lt
  rw [Input.cell, dite_eq_left c]
  simp only [UInt64.toNat_add, UInt64.toNat_mul, g, e1, e2, e3, UInt64.toNat_ofNat, Bytes.big,
    Nat.add_zero]
  omega

theorem cell_lt (i : UInt64) (h : i.toNat + 4 ≤ n.toNat) : (t.cell i).toNat < 4294967296 := by
  rw [cell_eq t i h]; exact big4_lt _ _

theorem little_lt (b : Bytes) (k : Nat) : ∀ p, b.little p k < 256 ^ k := by
  induction k with
  | zero => intro p; simp [Bytes.little]
  | succ k ih =>
    intro p
    have := (b.byte p).toNat_lt
    have := ih (p + 1)
    simp only [Bytes.little, Nat.pow_succ]
    omega

theorem half_eq (i : UInt64) (h : i.toNat + 2 ≤ 2 ^ 64) :
    (t.half i).toNat = t.view.little i.toNat 2 := by
  have e1 : (i + 1).toNat = i.toNat + 1 := by simp; omega
  have b0 := (t.view.byte i.toNat).toNat_lt
  have b1 := (t.view.byte (i.toNat + 1)).toNat_lt
  simp only [Input.half, UInt64.toNat_add, UInt64.toNat_mul, at_eq, e1, UInt64.toNat_ofNat,
    Bytes.little]
  omega

theorem word_eq (i : UInt64) (h : i.toNat + 4 ≤ 2 ^ 64) :
    (t.word i).toNat = t.view.little i.toNat 4 := by
  have e2 : (i + 2).toNat = i.toNat + 2 := by simp; omega
  have h0 := half_eq t i (by omega)
  have h2 := half_eq t (i + 2) (by omega)
  have b0 := little_lt t.view 2 i.toNat
  have b2 := little_lt t.view 2 (i.toNat + 2)
  have split : t.view.little i.toNat 4 =
      t.view.little i.toNat 2 + t.view.little (i.toNat + 2) 2 * 65536 := by
    simp only [Bytes.little, Nat.add_assoc, Nat.reduceAdd]; omega
  simp only [split, Input.word, UInt64.toNat_add, UInt64.toNat_mul, h0, h2, e2,
    UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- One comparison of `reads%`. -/
theorem at_beq (q c : UInt64) (k : Nat) (b : UInt8) (hq : q.toNat = k) (hc : c.toNat = b.toNat) :
    (t.at q == c) = (t.view.byte k == b) := by
  subst hq
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, at_eq, hc, UInt8.toNat_inj]

/-- Two chains of comparisons agree if their first and their other ones do. -/
theorem and_same {a b c d : Bool} (h : a = b) (h' : c = d) : (a && c) = (b && d) := by
  rw [h, h']

/-- `same_text "text"` proves that `reads%` of the text means what the specification says. -/
syntax "same_text " str : tactic

/-- The same for `begins%`. -/
syntax "same_begins " str : tactic

/-- The same for `is%`. -/
syntax "same_is " str : tactic

macro_rules
  | `(tactic| same_text $s) => do
    let bytes := s.getString.toList.map (·.toNat) ++ [0]
    let list ← bytes.foldrM (fun b l => `($(Lean.quote b) :: $l)) (← `([]))
    `(tactic| (
      rw [show closed $s = $list by decide]
      simp only [standsAt, Nat.add_assoc, Nat.reduceAdd]
      repeat' first
        | rfl
        | refine and_same (at_beq _ _ _ _ _ (by simp; try omega) (by decide)) ?_))
  | `(tactic| same_begins $s) =>
    `(tactic| (
      show _ = begins _ _ _
      unfold begins
      refine and_same (decide_eq_decide.mpr ?_) (by same_text $s)
      rw [UInt64.le_iff_toNat_le, show (closed $s).length = $(Lean.quote (s.getString.length + 1))
        by decide]
      exact Iff.rfl))
  | `(tactic| same_is $s) =>
    `(tactic| (
      show _ = LeanBoot.Spec.DeviceTree.is _ _ _
      unfold LeanBoot.Spec.DeviceTree.is
      refine and_same ?_ (by same_text $s)
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj,
        show (closed $s).length = $(Lean.quote (s.getString.length + 1)) by decide]
      exact eq_comm))

/-- Two texts that stand at one place agree as far as the shorter one goes. -/
theorem standsAt_take {b : Bytes} : ∀ {l l' : List UInt8} {p : Nat}, standsAt b p l = true →
    standsAt b p l' = true → l.length ≤ l'.length → l = l'.take l.length
  | [], _, _, _, _, _ => by simp
  | _ :: _, [], _, _, _, h => absurd h (by simp)
  | c :: cs, c' :: cs', p, h, h', hl => by
    simp only [standsAt, Bool.and_eq_true, beq_iff_eq] at h h'
    simp only [List.length_cons, List.take_succ_cons, Nat.add_le_add_iff_right] at hl ⊢
    rw [← h.1, ← h'.1, ← standsAt_take h.2 h'.2 hl]

/-- Texts none of which starts another. -/
def apart (texts : List String) : Bool :=
  texts.all fun a => texts.all fun b => a = b || closed a != (closed b).take (closed a).length

/-- So at most one of them stands at a place. -/
theorem begins_one {b : Bytes} {s : Span} {texts : List String} (h : apart texts = true)
    {x y : String} (hx : x ∈ texts) (hy : y ∈ texts) (bx : begins b s x = true)
    (by_ : begins b s y = true) : x = y := by
  simp only [apart, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  simp only [begins, Bool.and_eq_true] at bx by_
  rcases Nat.le_total (closed x).length (closed y).length with hl | hl
  · exact (h x hx y hy).resolve_right fun k => k (standsAt_take bx.2 by_.2 hl)
  · exact ((h y hy x hx).resolve_right fun k => k (standsAt_take by_.2 bx.2 hl)).symm

end LeanBoot.Core

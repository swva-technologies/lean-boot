-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Mapping
import LeanBoot.Refinement.Rows
import LeanBoot.Spec.Mapping

/-!
# Page mapping: what an entry's bits mean

An entry is a sum whose parts do not overlap, so each part can be read back by division. The
architecture's reading of an entry, `LeanBoot.Mapping.leafEntry`, and the core's own, `accessOf`,
both give back the use that the entry was made for.
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping

/-- The core's number for a use. -/
def num : Access → UInt64
  | .nothing => 0
  | .open => 1
  | .code => 2
  | .constants => 3
  | .data => 4
  | .device => 5

/-- The core's number for a question. -/
def needNum : Need → UInt64
  | .read => 0
  | .write => 1
  | .execute => 2
  | .data => 3
  | .open => 4
  | .device => 5

theorem num_inj {a b : Access} (h : num a = num b) : a = b := by
  revert h; cases a <;> cases b <;> decide

theorem suits_eq (a : Access) (need : Need) : suits (num a) (needNum need) = a.meets need := by
  cases a <;> cases need <;> decide

/-- The entry that maps `size` pages from `first` on. -/
def entry (first size : Nat) (a : Access) : UInt64 :=
  leaf (UInt64.ofNat first) (UInt64.ofNat size) (num a)

/-- The entry that points to table `t`. -/
def link (base t : Nat) : UInt64 := UInt64.ofNat (base + (t + 3) * 4096 + 3)

/-- The bits of an entry for a use. -/
def bitsNat : Access → Nat
  | .nothing => 0
  | .open => 2 * 2 ^ 53 + 0x701
  | .code => 2 * 2 ^ 53 + 0x781
  | .constants => 3 * 2 ^ 53 + 0x781
  | .data => 3 * 2 ^ 53 + 0x701
  | .device => 3 * 2 ^ 53 + 0x705

theorem bits_eq {a : Access} (h : a ≠ .nothing) : (bits (num a)).toNat = bitsNat a := by
  cases a <;> first | exact absurd rfl h | decide

theorem ofNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem entry_nothing (first size : Nat) : entry first size .nothing = 0 := by
  simp [entry, leaf, num]

theorem bitsNat_lt (a : Access) : bitsNat a < 2 ^ 55 := by cases a <;> decide

theorem entry_nat {first size : Nat} {a : Access} (hf : first < 2 ^ 27) (hs : size < 2 ^ 64)
    (h : a ≠ .nothing) :
    (entry first size a).toNat = first * 4096 + bitsNat a + if size = 1 then 2 else 0 := by
  have n0 : num a ≠ 0 := fun e => h (num_inj (b := .nothing) e)
  have e1 : UInt64.ofNat size = 1 ↔ size = 1 := by
    rw [← UInt64.toNat_inj, ofNat_small hs]; rfl
  have lt := bitsNat_lt a
  unfold entry leaf
  rw [ite_eq_right n0]
  simp only [UInt64.toNat_add, UInt64.toNat_mul, bits_eq h, ofNat_small (Nat.lt_trans hf (by decide)),
    e1]
  split <;> simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] <;> omega

theorem accessOf_entry {first size : Nat} {a : Access} (hf : first < 2 ^ 27) (hs : size < 2 ^ 64) :
    accessOf (entry first size a) = num a := by
  by_cases h : a = .nothing
  · subst h; rw [entry_nothing]; decide
  have e := entry_nat (a := a) hf hs h
  generalize entry first size a = x at e
  have e2 : x % 2 ≠ 0 := by
    rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_mod]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    split at e <;> cases a <;> simp only [bitsNat] at e <;> first | exact absurd rfl h | omega
  unfold accessOf
  rw [ite_eq_right e2]
  simp only [← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  split at e <;> cases a <;> simp only [bitsNat, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e <;>
    first
    | exact absurd rfl h
    | (repeat' split) <;> first | rfl | omega

/-- An entry that maps more than a page never looks like a link, unlike the entry of a page. -/
theorem entry_mod {first size : Nat} {a : Access} (hf : first < 2 ^ 27) (hs : size < 2 ^ 64)
    (h : size ≠ 1) : entry first size a % 4 ≠ 3 := by
  by_cases n : a = .nothing
  · subst n; rw [entry_nothing]; decide
  have e := entry_nat (a := a) hf hs n
  rw [ite_eq_right h] at e
  rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_mod]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  cases a <;> simp only [bitsNat] at e <;> first | exact absurd rfl n | omega

section Links
variable {base t : Nat} (hb : base % 4096 = 0) (ht : base + (t + 4) * 4096 ≤ 2 ^ 39)
include hb ht

theorem link_nat : (link base t).toNat = base + (t + 3) * 4096 + 3 := ofNat_small (by omega)

theorem link_mod : link base t % 4 = 3 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_mod, link_nat hb ht]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega

theorem link_fields : field (link base t) 0 1 = 1 ∧ field (link base t) 1 1 = 1 ∧
    field (link base t) 0 2 = 3 ∧ field (link base t) 2 10 = 0 ∧ field (link base t) 48 16 = 0 ∧
    field (link base t) 12 36 * 4096 = base + (t + 3) * 4096 := by
  simp only [field, link_nat hb ht]; omega

theorem link_target {b : UInt64} (e : b.toNat = base) :
    ((link base t % 281474976710656 - b) / 4096 - 3).toNat = t := by
  have := link_nat hb ht
  simp only [UInt64.toNat_sub, UInt64.toNat_div, UInt64.toNat_mod, this, e, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  omega
end Links

/-- What the processor finds in an entry is what it was made for. -/
theorem leafEntry_entry {first size : Nat} {a : Access} (hf : first < 2 ^ 27)
    (hs : size = 1 ∨ size = 512 ∨ size = 2 ^ 18) (al : first % size = 0) (h : a ≠ .nothing)
    {address : Nat} (ha : first * 4096 ≤ address ∧ address < (first + size) * 4096) :
    leafEntry (entry first size a) (size * 4096) address = a.shown address := by
  have e := entry_nat (a := a) hf (by omega : size < 2 ^ 64) h
  have key : first * 4096 + address % (size * 4096) = address := by
    rcases hs with rfl | rfl | rfl <;> omega
  have hm : first * 4096 % (size * 4096) = 0 := by
    rcases hs with rfl | rfl | rfl <;> omega
  have fs : ∃ r, a.rights = some r ∧ field (entry first size a) 2 3 < 2 ∧
      field (entry first size a) 5 2 = 0 ∧ field (entry first size a) 8 4 = 7 ∧
      field (entry first size a) 48 5 = 0 ∧ field (entry first size a) 54 10 = 1 ∧
      field (entry first size a) 12 36 = first ∧
      (⟨field (entry first size a) 7 1 = 0, field (entry first size a) 53 1 = 0,
        field (entry first size a) 2 3 = 1⟩ : Rights) = r := by
    simp only [field, e]
    split <;> cases a <;> first | exact absurd rfl h | skip
    all_goals
      refine ⟨_, rfl, ?_⟩
      simp only [bitsNat, Use.rights, Rights.mk.injEq]
      and_intros <;>
        first | omega | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)
  obtain ⟨r, hr, f1, f2, f3, f4, f5, f6, f7⟩ := fs
  unfold leafEntry Access.shown
  rw [f6, ite_eq_left ⟨f1, f2, f3, f4, f5, hm⟩, f7, key, hr]

theorem entry_valid {first size : Nat} {a : Access} (hf : first < 2 ^ 27) (hs : size < 2 ^ 64)
    (h : a ≠ .nothing) : field (entry first size a) 0 1 = 1 ∧
      field (entry first size a) 1 1 = if size = 1 then 1 else 0 := by
  have e := entry_nat (a := a) hf hs h
  simp only [field, e]
  split <;> cases a <;> first | exact absurd rfl h | (simp only [bitsNat]; omega)

/-- Only the rights change when memory is given another use. -/
theorem entry_gentle {first size : Nat} {a b : Access} (hf : first < 2 ^ 27) (hs : size < 2 ^ 64)
    (h : a = .nothing ∨ b = .nothing ∨ (a = .device ↔ b = .device)) :
    Gentle (entry first size a) (entry first size b) := by
  by_cases ha : a = .nothing
  · subst ha; rw [entry_nothing]; exact .inr (.inl (by decide))
  by_cases hb : b = .nothing
  · subst hb; rw [entry_nothing first size]; exact .inr (.inr (.inl (by decide)))
  have h := (h.resolve_left ha).resolve_left hb
  refine .inr (.inr (.inr ?_))
  simp only [field, entry_nat hf hs ha, entry_nat hf hs hb]
  split <;> cases a <;> cases b <;> simp only [bitsNat] <;>
    first
    | exact absurd rfl ha
    | exact absurd rfl hb
    | exact absurd (h.mp rfl) (by decide)
    | exact absurd (h.mpr rfl) (by decide)
    | (and_intros <;> first | exact True.intro | omega)

end LeanBoot.Core.Mapping

-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Names
import LeanBoot.Spec.Names
import LeanBoot.Memory.Refinement

/-!
# Directories: the loops

`seek` finds the first number with a property, and `fill` writes a row of words.
-/

namespace LeanBoot.Core.Names

open LeanBoot.Spec.Names (first)

variable {n w : UInt64}

theorem add_eq {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem mul_eq {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

theorem sub_eq {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

theorem first_bounds (q : Nat → Bool) : ∀ most x, x ≤ first q most x ∧ first q most x ≤ x + most
  | 0, x => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | most + 1, x => by
    unfold first
    split
    · omega
    · have := first_bounds q most (x + 1); omega

/-- What a search leaves behind. -/
structure Sought (m m' : Mem w) (to : UInt64) (most found : Nat) : Prop where
  /-- The answer is in its word. -/
  found : (m'.read to.toNat).toNat = found
  /-- No other changed. -/
  others : ∀ j, j ≠ to.toNat → m'.read j = m.read j
  /-- There was one round for each number at most. -/
  rounds : m'.rounds ≤ m.rounds + most

theorem seek_did {m : Mem w} {most x to : UInt64} {h : to.toNat < 32}
    {p : UInt64 → Mem w → Bool} {q : Nat → Bool} (small : x.toNat + most.toNat < 2 ^ 64)
    (hp : ∀ i m', (∀ j, j ≠ to.toNat → m'.read j = m.read j) → x.toNat ≤ i.toNat →
      i.toNat < x.toNat + most.toNat → p i m' = q i.toNat) :
    Sought m (seek m most x to h p) to most.toNat (first q most.toNat x.toNat) := by
  unfold seek
  refine loop_rule
    (P := fun left i m' => i.toNat + left = x.toNat + most.toNat ∧ x.toNat ≤ i.toNat ∧
      m'.rounds + left = m.rounds + most.toNat ∧ (∀ j, j ≠ to.toNat → m'.read j = m.read j) ∧
      (m'.read to.toNat).toNat = x.toNat + most.toNat ∧
      first q left i.toNat = first q most.toNat x.toNat)
    (Q := fun m' => Sought m m' to most.toNat (first q most.toNat x.toNat)) ?_ ?_ ?_
  · intro left i m' ⟨h1, h2, h3, h4, h5, h6⟩
    rw [hp i m'.tick h4 h2 (by omega)]
    rw [first] at h6
    by_cases c : q i.toNat = true
    · rw [ite_eq_left c] at h6 ⊢
      refine ⟨by simp [h6], fun j hj => ?_, by simp; omega⟩
      rw [Mem.read_put, ite_eq_right hj]; exact h4 j hj
    · rw [ite_eq_right c] at h6 ⊢
      have e : (i + 1).toNat = i.toNat + 1 := add_eq (by rw [UInt64.toNat_one]; omega)
      refine ⟨by omega, by omega, by simp; omega, h4, h5, ?_⟩
      rw [e]; exact h6
  · intro i m' ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, h4, by omega⟩
    rw [h5, ← h6]; exact h1.symm
  · refine ⟨rfl, Nat.le_refl _, by simp, fun j hj => ?_, ?_, rfl⟩
    · rw [Mem.read_put, ite_eq_right hj]
    · rw [Mem.read_put, ite_eq_left rfl, add_eq small]

/-- What filling leaves behind. -/
structure Filled (m m' : Mem w) (count to : UInt64) (f : UInt64 → UInt64) : Prop where
  /-- The row is written. -/
  row : ∀ i, i < count.toNat → m'.read (to.toNat + i) = f (UInt64.ofNat i)
  /-- No other word changed. -/
  others : ∀ j, j < to.toNat ∨ to.toNat + count.toNat ≤ j → m'.read j = m.read j
  /-- There was one round for each word. -/
  rounds : m'.rounds ≤ m.rounds + count.toNat

theorem fill_did {m : Mem w} {count to : UInt64} {hc : count.toNat < 32} {f : UInt64 → UInt64}
    (room : to.toNat + (m.read count.toNat).toNat ≤ w.toNat) :
    Filled m (fill m count hc to fun i _ => f i) (m.read count.toNat) to f := by
  have hw := w.toNat_lt
  unfold fill
  rw [Mem.word_eq]
  generalize m.read count.toNat = c at room
  refine loop_rule
    (P := fun left i m' => i.toNat + left = c.toNat ∧ m'.rounds = m.rounds + i.toNat ∧
      (∀ k, k < i.toNat → m'.read (to.toNat + k) = f (UInt64.ofNat k)) ∧
      ∀ j, j < to.toNat ∨ to.toNat + i.toNat ≤ j → m'.read j = m.read j)
    (Q := fun m' => Filled m m' c to f) ?_ ?_ ?_
  · intro left i m' ⟨h1, h2, h3, h4⟩
    have e : (i + 1).toNat = i.toNat + 1 := add_eq (by rw [UInt64.toNat_one]; omega)
    have a : (to + i).toNat = to.toNat + i.toNat := add_eq (by omega)
    dsimp only
    rw [dite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by omega))]
    refine ⟨by omega, by simp; omega, fun k hk => ?_, fun j hj => ?_⟩
    · rw [Mem.read_set, a]
      by_cases last : k = i.toNat
      · rw [ite_eq_left (by omega), last]; simp
      · rw [ite_eq_right (by omega)]; exact h3 k (by omega)
    · rw [Mem.read_set, a, ite_eq_right (by omega)]; exact h4 j (by omega)
  · intro i m' ⟨h1, h2, h3, h4⟩
    have h1 : i.toNat = c.toNat := h1
    rw [h1] at h2 h3 h4
    exact ⟨h3, h4, Nat.le_of_eq h2⟩
  · refine ⟨by simp, by simp, fun k hk => ?_, fun _ _ => rfl⟩
    simp at hk

end LeanBoot.Core.Names

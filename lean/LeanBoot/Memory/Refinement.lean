-- SPDX-License-Identifier: MIT
import LeanBoot.Memory.Impl

/-!
# Memory the caller supplies: what a load, a store and the loop do
-/

namespace LeanBoot.Core

namespace Mem

/-- Word `j`, for specifications: 0 outside the memory. -/
noncomputable def read {w : UInt64} (m : Mem w) (j : Nat) : UInt64 := m.words.getD j 0

variable {w : UInt64} (m : Mem w)

@[simp] theorem get_eq (i : UInt64) (h : i.toNat < w.toNat) : m.get i h = m.read i.toNat := by
  have h' : i.toNat < m.words.size := m.sized ▸ h
  simp [get, read, Array.getD, h']

@[simp] theorem read_set (i v : UInt64) (h : i.toNat < w.toNat) (j : Nat) :
    (m.set i v h).read j = if j = i.toNat then v else m.read j := by
  have h' : i.toNat < m.words.size := m.sized ▸ h
  simp only [set, read, Array.getD_eq_getD_getElem?, Array.getElem?_set]
  by_cases e : j = i.toNat
  · subst e; simp
  · rw [ite_eq_right (fun x => e x.symm), ite_eq_right e]

@[simp] theorem rounds_set (i v : UInt64) (h : i.toNat < w.toNat) :
    (m.set i v h).rounds = m.rounds := rfl

@[simp] theorem word_eq (i : UInt64) (h : i.toNat < 32) : m.word i h = m.read i.toNat := by
  simp [word]

@[simp] theorem read_put (i v : UInt64) (h : i.toNat < 32) (j : Nat) :
    (m.put i v h).read j = if j = i.toNat then v else m.read j := by simp [put]

@[simp] theorem rounds_put (i v : UInt64) (h : i.toNat < 32) :
    (m.put i v h).rounds = m.rounds := rfl

@[simp] theorem read_tick (j : Nat) : m.tick.read j = m.read j := rfl

@[simp] theorem rounds_tick : m.tick.rounds = m.rounds + 1 := rfl

end Mem

/-- How to prove something of a loop. `P` holds before each round, with the rounds that
are left, and `Q` when the loop ends. -/
theorem loop_rule {w : UInt64} {round : UInt64 → Mem w → Round w}
    (P : Nat → UInt64 → Mem w → Prop) (Q : Mem w → Prop)
    (step : ∀ left x m, P (left + 1) x m → match round x m.tick with
      | .again x m => P left x m
      | .stop m => Q m)
    (out : ∀ x m, P 0 x m → Q m) {most x : UInt64} {m : Mem w} (start : P most.toNat x m) :
    Q (loop most x m round) := by
  generalize hk : most.toNat = k at start
  induction k generalizing most x m with
  | zero =>
    have : most = 0 := UInt64.toNat_inj.mp hk
    rw [loop, dite_eq_left this]; exact out x m start
  | succ k ih =>
    have hne : most ≠ 0 := by rintro rfl; cases hk
    have e : (most - 1).toNat = k := by
      have := most.toNat_lt
      simp only [UInt64.toNat_sub, UInt64.toNat_one]
      omega
    have s := step k x m start
    rw [loop, dite_eq_right hne]
    generalize round x m.tick = r at s ⊢
    cases r with
    | again x m => exact ih e s
    | stop m => exact s

end LeanBoot.Core

/-!
# Calls: what a caller hands over
-/

namespace LeanBoot.Core

/-- How much memory a caller hands over to a core that reads. -/
structure Sizes where
  /-- The bytes to read. -/
  bytes : UInt64
  /-- The words for the answer. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat

/-- The words as the caller left them: anything at all. -/
def Sizes.mem (s : Sizes) (earlier : Nat → UInt64) : Mem s.words :=
  ⟨Array.ofFn fun i : Fin s.words.toNat => earlier i, by simp, s.enough, 0⟩

theorem Sizes.mem_read (s : Sizes) (earlier : Nat → UInt64) {j : Nat} (h : j < 32) :
    (s.mem earlier).read j = earlier j := by
  have := s.enough
  have h' : j < s.words.toNat := by omega
  simp [Sizes.mem, Mem.read, Array.getD, h']

/-- The rounds that were counted. It has a name of its own so that Lean's kernel, when it compares
two of these, does not work out the memory. -/
def spent {w : UInt64} (m : Mem w) : Nat := m.rounds

theorem spent_eq {w : UInt64} (m : Mem w) : m.rounds = spent m := rfl

theorem after_eq {n w : UInt64} (t : Input n) (m : Mem w) : Mem.after t m = m := rfl

end LeanBoot.Core

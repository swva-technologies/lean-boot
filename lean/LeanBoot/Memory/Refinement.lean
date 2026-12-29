-- SPDX-License-Identifier: MIT
import LeanBoot.Memory.Impl

/-!
# Memory the caller supplies: what a load, a store and the loop do
-/

namespace LeanBoot.Core

/-- An input with these bytes, for what a caller hands over. Its address says nothing. -/
noncomputable def Input.holding {n : UInt64} (bytes : Array UInt8) (sized : bytes.size = n.toNat) : Input n :=
  ⟨0, (bytes = ·), bytes, sized, rfl⟩

@[simp] theorem Input.bytes_holding {n : UInt64} (bytes : Array UInt8) (sized : bytes.size = n.toNat) :
    (Input.holding bytes sized).bytes = bytes :=
  (congrFun (Classical.choose_spec (Input.holding bytes sized).one).2 bytes).mpr rfl

namespace Mem

/-- A memory with these words, for what a caller hands over. No round was made with it. -/
def holding {w : UInt64} (words : Array UInt64) (sized : words.size = w.toNat) (room : 32 ≤ w.toNat) : Mem w :=
  ⟨words, sized, room, (0 = ·), 0, rfl⟩

@[simp] theorem words_holding {w : UInt64} (words : Array UInt64) (sized : words.size = w.toNat)
    (room : 32 ≤ w.toNat) : (holding words sized room).words = words := rfl

@[simp] theorem rounds_holding {w : UInt64} (words : Array UInt64) (sized : words.size = w.toNat)
    (room : 32 ≤ w.toNat) : (holding words sized room).rounds = 0 :=
  (congrFun (Classical.choose_spec (holding words sized room).one) 0).mpr rfl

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

/-- It takes one step, whatever the memories are, so that Lean's kernel need not work them out to see it. -/
theorem rounds_congr {v : UInt64} {m : Mem w} {m' : Mem v} (h : m.isRounds = m'.isRounds) : m.rounds = m'.rounds :=
  ((congrFun (Classical.choose_spec m.one) m'.rounds).trans
    ((congrFun h _).trans (congrFun (Classical.choose_spec m'.one) m'.rounds).symm)).mpr rfl

@[simp] theorem rounds_set (i v : UInt64) (h : i.toNat < w.toNat) :
    (m.set i v h).rounds = m.rounds := rounds_congr rfl

@[simp] theorem word_eq (i : UInt64) (h : i.toNat < 32) : m.word i h = m.read i.toNat := by
  simp [word]

@[simp] theorem read_put (i v : UInt64) (h : i.toNat < 32) (j : Nat) :
    (m.put i v h).read j = if j = i.toNat then v else m.read j := by simp [put]

@[simp] theorem rounds_put (i v : UInt64) (h : i.toNat < 32) :
    (m.put i v h).rounds = m.rounds := rounds_congr rfl

@[simp] theorem read_tick (j : Nat) : m.tick.read j = m.read j := rfl

@[simp] theorem rounds_tick : m.tick.rounds = m.rounds + 1 :=
  (congrFun (Classical.choose_spec m.tick.one) (m.rounds + 1)).mpr rfl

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
  .holding (Array.ofFn fun i : Fin s.words.toNat => earlier i) (by simp) s.enough

theorem Sizes.mem_read (s : Sizes) (earlier : Nat → UInt64) {j : Nat} (h : j < 32) :
    (s.mem earlier).read j = earlier j := by
  have := s.enough
  have h' : j < s.words.toNat := by omega
  simp [Sizes.mem, Mem.read, Array.getD, h']

@[simp] theorem Sizes.mem_rounds (s : Sizes) (earlier : Nat → UInt64) : (s.mem earlier).rounds = 0 :=
  Mem.rounds_holding ..

/-- The rounds that were counted. It has a name of its own so that Lean's kernel, when it compares
two of these, does not work out the memory. -/
noncomputable def spent {w : UInt64} (m : Mem w) : Nat := m.rounds

theorem spent_eq {w : UInt64} (m : Mem w) : m.rounds = spent m := rfl

end LeanBoot.Core

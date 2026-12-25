-- SPDX-License-Identifier: MIT

/-!
# Memory the caller supplies, and the one loop

A core reads bytes that someone else may have written (`Input`) and works in 64-bit
words of its own (`Mem`). In the model both are arrays. In the compiled code each is a
bare pointer with no header in front of it, and every access is one load or store.

The five `extern` definitions here are trusted: nothing proves that the C text does what
the Lean definition beside it says. Two facts make them right.

* **Bounds.** Each access takes a proof that the index is inside the memory, so one
  outside it does not elaborate. The size is part of the type.
* **One owner.** A store in place is right only if nothing else still uses the old
  contents. Lean's compiler shares a value by changing its reference count, and the
  audit of the compiled form refuses that. A core that did it would not link either.

**Work is counted by the code that runs.** `Mem` has a count of rounds that exists only
in the model. `loop` raises it once a round, and is the only recursion the audit
lets a core have. So the count a core ends with is the number of times its loops went
round, those inside other loops included.
-/

namespace LeanBoot.Core

/-- Bytes to read, `n` of them. -/
structure Input (n : UInt64) where
  /-- Their contents, in the model only. -/
  bytes : Array UInt8
  /-- There are `n`. -/
  sized : bytes.size = n.toNat

/-- Loads byte `i`. -/
@[extern c inline "((uint64_t)((uint8_t const *)#2)[#3])"]
def Input.get {n : UInt64} (t : @& Input n) (i : UInt64) (h : i.toNat < n.toNat) : UInt64 :=
  (t.bytes[i.toNat]'(t.sized ▸ h)).toUInt64

/-- Words to work in, `w` of them. -/
structure Mem (w : UInt64) where
  /-- Their contents, in the model only. -/
  words : Array UInt64
  /-- There are `w`. -/
  sized : words.size = w.toNat
  /-- A core keeps what it has to remember in the first 32, which are always there. -/
  room : 32 ≤ w.toNat
  /-- How many rounds loops have made with this memory, in the model only. -/
  rounds : Nat

namespace Mem

/-- Word `j`, for specifications: 0 outside the memory. -/
noncomputable def read {w : UInt64} (m : Mem w) (j : Nat) : UInt64 := m.words.getD j 0

/-- Loads word `i`. -/
@[extern c inline "((uint64_t const *)#2)[#3]"]
def get {w : UInt64} (m : @& Mem w) (i : UInt64) (h : i.toNat < w.toNat) : UInt64 :=
  m.words[i.toNat]'(m.sized ▸ h)

/-- Stores `v` at word `i`. -/
@[extern c inline "(((uint64_t *)#2)[#3] = #4, #2)"]
def set {w : UInt64} (m : Mem w) (i v : UInt64) (h : i.toNat < w.toNat) : Mem w :=
  ⟨m.words.set i.toNat v (m.sized ▸ h), by simp [m.sized], m.room, m.rounds⟩

/-- Loads one of the first 32 words. -/
@[inline] def word {w : UInt64} (m : @& Mem w) (i : UInt64) (h : i.toNat < 32 := by decide) :
    UInt64 :=
  m.get i (Nat.lt_of_lt_of_le h m.room)

/-- Stores one of the first 32 words. -/
@[inline] def put {w : UInt64} (m : Mem w) (i v : UInt64) (h : i.toNat < 32 := by decide) :
    Mem w :=
  m.set i v (Nat.lt_of_lt_of_le h m.room)

/-- Counts one round. Nothing happens when it runs. -/
@[extern c inline "#2"]
def tick {w : UInt64} (m : Mem w) : Mem w := { m with rounds := m.rounds + 1 }

/-- Ends the use of the input, for an exported call. Lean would otherwise give back a
reference to it, and the input is the caller's bare memory, with no count of references.
Nothing happens when it runs. -/
@[extern c inline "#4"]
def after {n w : UInt64} (_t : Input n) (m : Mem w) : Mem w := m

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

/-- What a round of a loop decides. The compiled code never builds one. -/
inductive Round (w : UInt64) where
  /-- Go round again, from here. -/
  | again (x : UInt64) (m : Mem w)
  /-- Stop. -/
  | stop (m : Mem w)

/-- The one loop. It goes round until `round` stops it, and at most `most` times. -/
@[specialize] def loop {w : UInt64} (most x : UInt64) (m : Mem w)
    (round : UInt64 → Mem w → Round w) : Mem w :=
  if _h : most = 0 then m
  else match round x m.tick with
    | .again x m => loop (most - 1) x m round
    | .stop m => m
termination_by most.toNat
decreasing_by
  have : most.toNat ≠ 0 := fun e => _h (UInt64.toNat_inj.mp e)
  have := most.toNat_lt
  simp only [UInt64.toNat_sub, UInt64.toNat_one]
  omega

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
    split at s
    next => exact ih e s
    next => exact s

end LeanBoot.Core

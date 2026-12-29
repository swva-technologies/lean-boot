-- SPDX-License-Identifier: MIT

/-!
# Memory the caller supplies, and the one loop

A core reads bytes that someone else may have written (`Input`) and works in 64-bit
words of its own (`Mem`). In the model both are arrays. In the compiled code each is a
bare address with no header in front of it, and every access is one load or store.

The three `extern` definitions here are trusted: nothing proves that the C text does what
the Lean definition beside it says. `scripts/check_memory.py` holds each to the one instruction
that it must be. Three facts make them right.

* **Bounds.** Each access takes a proof that the index is inside the memory, so one
  outside it does not elaborate. The size is part of the type.
* **One owner.** A store in place is right only if nothing else still uses the old
  contents. Lean's compiler shares a value by changing its reference count, and the
  audit of the compiled form refuses that. A core that did it would not link either.
* **Only this unit makes a memory or an input.** What only the model has is held in statements and
  proofs, which Lean's compiler drops. So a core that made one of its own, with a count or bytes of its
  choice, would compile to nothing that shows it. The audit refuses a core that does, or that
  looks at an address.

**Work is counted by the code that runs.** `Mem` has a count of rounds that exists only
in the model. `loop` raises it once a round, and is the only recursion the audit
lets a core have. So the count a core ends with is the number of times its loops went
round, those inside other loops included.
-/

namespace LeanBoot.Core

/-- Bytes to read, `n` of them. -/
structure Input (n : UInt64) where
  /-- Where they are. When it runs, an input is this address and nothing else. -/
  address : UInt64
  /-- Which contents they have, in the model only. -/
  isBytes : Array UInt8 → Prop
  /-- There is one such content, of `n` bytes. -/
  one : ∃ bytes, bytes.size = n.toNat ∧ (bytes = ·) = isBytes

/-- Their contents. -/
noncomputable def Input.bytes {n : UInt64} (t : Input n) : Array UInt8 := Classical.choose t.one

/-- There are `n`. -/
theorem Input.sized {n : UInt64} (t : Input n) : t.bytes.size = n.toNat := (Classical.choose_spec t.one).1

/-- Loads byte `i`. -/
@[extern c inline "((uint64_t)((uint8_t const *)#2)[#3])"]
def Input.get {n : UInt64} (t : Input n) (i : UInt64) (h : i.toNat < n.toNat) : UInt64 :=
  (t.bytes[i.toNat]'(t.sized ▸ h)).toUInt64

/-- Words to work in, `w` of them. -/
structure Mem (w : UInt64) where
  /-- Their contents, in the model only. -/
  words : Array UInt64
  /-- There are `w`. -/
  sized : words.size = w.toNat
  /-- A core keeps what it has to remember in the first 32, which are always there. -/
  room : 32 ≤ w.toNat
  /-- Which count of rounds it has, in the model only. -/
  isRounds : Nat → Prop
  /-- There is one such count. -/
  one : ∃ rounds, (rounds = ·) = isRounds

namespace Mem

/-- How many rounds loops have made with this memory. -/
noncomputable def rounds {w : UInt64} (m : Mem w) : Nat := Classical.choose m.one

/-- Loads word `i`. -/
@[extern c inline "((uint64_t const *)#2)[#3]"]
def get {w : UInt64} (m : @& Mem w) (i : UInt64) (h : i.toNat < w.toNat) : UInt64 :=
  m.words[i.toNat]'(m.sized ▸ h)

/-- Stores `v` at word `i`. -/
@[extern c inline "(((uint64_t *)#2)[#3] = #4, #2)"]
def set {w : UInt64} (m : Mem w) (i v : UInt64) (h : i.toNat < w.toNat) : Mem w :=
  ⟨m.words.set i.toNat v (m.sized ▸ h), by simp [m.sized], m.room, m.isRounds, m.one⟩

/-- Loads one of the first 32 words. -/
@[inline] def word {w : UInt64} (m : @& Mem w) (i : UInt64) (h : i.toNat < 32 := by decide) :
    UInt64 :=
  m.get i (Nat.lt_of_lt_of_le h m.room)

/-- Stores one of the first 32 words. -/
@[inline] def put {w : UInt64} (m : Mem w) (i v : UInt64) (h : i.toNat < 32 := by decide) :
    Mem w :=
  m.set i v (Nat.lt_of_lt_of_le h m.room)

/-- Counts one round. Nothing happens when it runs. -/
@[inline] def tick {w : UInt64} (m : Mem w) : Mem w :=
  { m with isRounds := (m.rounds + 1 = ·), one := ⟨_, rfl⟩ }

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

end LeanBoot.Core

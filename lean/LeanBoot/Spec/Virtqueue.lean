-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# The virtio queue, driver side: what the core must answer

A split queue (Virtio 1.2, section 2.7) of a size that the firmware picks. Its descriptors are
shared out once and for all: slot `i` has the three from `3 * i` on, and a request takes one
slot. So a descriptor that a device may still use is never written again.

The rings are in memory that the backend can change at any time. The core never reads them. It
says what to store in them, and is given the numbers that were read from them, each once.

**A backend that breaks the rules is not believed again.** After a completion that names no
pending request, or more bytes than the device was allowed to write, every call is refused until
the queue is started anew. The caller resets the device then.
-/

namespace LeanBoot.Spec.Virtqueue

open LeanBoot.Virtqueue

/-- How many descriptors a slot has, and so the most buffers of a request. -/
def each : Nat := 3

/-- How many slots the firmware keeps room for. A queue of 64 descriptors has as many. -/
def most : Nat := 21

/-- What the driver remembers of a queue. -/
structure State where
  /-- The memory that both sides can reach. -/
  pool : Span
  /-- How many descriptors the queue has. -/
  size : Nat
  /-- The request in each slot, if there is one. -/
  slots : List (Option Request)
  /-- The number of the next request. -/
  next : Nat
  /-- How many completions were accepted, as the used ring counts them. -/
  seen : Nat
  /-- How many requests were made, as the available ring counts them. -/
  made : Nat
  /-- The backend has broken the rules. -/
  broken : Bool

/-- The largest queue that the firmware uses and the device has. 0 if the device's queue holds
no block request. -/
def sizeFor (offered : Nat) : Nat :=
  if 64 ≤ offered then 64 else if 32 ≤ offered then 32 else if 16 ≤ offered then 16
  else if 8 ≤ offered then 8 else if 4 ≤ offered then 4 else 0

/-- A queue of a device that offers so many descriptors, if there is room for so many slots.
A pool that runs past the end of the address space is refused, as a queue too small is: no
request ever fits then. -/
def fresh (room offered : Nat) (pool : Span) : State :=
  let size := if pool.start + pool.length < 2 ^ 64 then sizeFor offered else 0
  ⟨if size = 0 then ⟨0, 0⟩ else pool, size, List.replicate (min (size / each) room) none, 1, 0, 0,
    false⟩

/-- The bytes of some buffers. -/
def total (buffers : List Span) : Nat := (buffers.map (·.length)).sum

/-- Whether a buffer may be given to the device. -/
def inPool (pool b : Span) : Bool :=
  0 < b.length ∧ pool.start ≤ b.start ∧ b.start + b.length ≤ pool.start + pool.length

/-- Whether a request can be made of these buffers. The device writes to the last ones, which
have `writable` bytes, and only reads the others. -/
def allowed (pool : Span) (buffers : List Span) (writable : Nat) : Bool :=
  0 < buffers.length ∧ buffers.length ≤ each ∧ buffers.all (inPool pool) ∧
    total buffers < 2 ^ 32 ∧ ∃ k ≤ buffers.length, writable = total (buffers.drop k)

/-- The two words of a descriptor (section 2.7.5) of a request in a slot: the address, and then
the length, the flags and the next descriptor. Flag 1 says that another descriptor follows, and
flag 2 that the device writes to the buffer. -/
def descriptor (slot : Nat) (buffers : List Span) (writable i : Nat) : Nat × Nat :=
  match buffers[i]? with
  | none => (0, 0)
  | some b =>
    let follows := i + 1 < buffers.length
    let written := total (buffers.drop i) ≤ writable
    (b.start, b.length + 2 ^ 32 * ((if follows then 1 else 0) + if written then 2 else 0) +
      2 ^ 48 * if follows then each * slot + i + 1 else 0)

/-- What a call answers. -/
inductive Answer where
  /-- The request was made. It is in this slot. The words are those of its descriptors, to store
  from descriptor `3 * slot` on, and that number goes to the place in the available ring, whose
  index becomes `index`. -/
  | sent (slot ticket : Nat) (words : List (Nat × Nat)) (place index : Nat)
  /-- The request in this slot is completed, and the device says that it wrote so much. -/
  | done (slot ticket length : Nat)
  /-- The backend has done nothing new. -/
  | nothing
  /-- A buffer is not allowed. -/
  | refused
  /-- Every slot has a request. -/
  | full
  /-- The backend has broken the rules, now or before. -/
  | broken
  deriving DecidableEq, Repr

/-- Makes a request. -/
def submit (s : State) (buffers : List Span) (writable : Nat) : State × Answer :=
  if s.broken then (s, .broken)
  else if !allowed s.pool buffers writable then (s, .refused)
  else match s.slots.findIdx? (·.isNone) with
    | none => (s, .full)
    | some i =>
      if 2 ^ 64 ≤ s.next + 1 then (s, .full)
      else
        ({ s with
            slots := s.slots.set i (some ⟨s.next, buffers, writable⟩)
            next := s.next + 1
            made := (s.made + 1) % 2 ^ 16 },
          .sent i s.next ((List.range each).map (descriptor i buffers writable))
            (s.made % s.size) ((s.made + 1) % 2 ^ 16))

/-- The request whose first descriptor has this number, if there is one. -/
def State.holds (s : State) (number : Nat) : Option Request :=
  if number % each = 0 then s.slots[number / each]?.join else none

/-- Looks at what the backend wrote. -/
def receive (s : State) (c : Claim) : State × Answer :=
  if s.broken then (s, .broken)
  else if c.index.toNat = s.seen then (s, .nothing)
  else match s.holds c.descriptor.toNat with
    | none => ({ s with broken := true }, .broken)
    | some r =>
      if c.length.toNat ≤ r.writable then
        ({ s with
            slots := s.slots.set (c.descriptor.toNat / each) none
            seen := (s.seen + 1) % 2 ^ 16 },
          .done (c.descriptor.toNat / each) r.ticket c.length.toNat)
      else ({ s with broken := true }, .broken)

/-- Where in the used ring the next completion will be. -/
def State.look (s : State) : Nat := s.seen % s.size

end LeanBoot.Spec.Virtqueue

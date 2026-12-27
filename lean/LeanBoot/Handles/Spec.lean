-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# Handles and protocols: what the core must answer

The table is a list of rows, each a protocol on a handle, in the order in which they were
installed. A handle is open while it has a row.

**A handle is a number that is given once.** The numbers count up from 1 and are never given
again, so an old handle can never name a new object. After 2^64 - 2 of them no more are made.
-/

namespace LeanBoot.Spec.Handles

open LeanBoot.Handles

/-- A protocol's GUID, as the two 64-bit words it is in memory. -/
abbrev Id := UInt64 × UInt64

deriving instance DecidableEq for Row

/-- A protocol on a handle. -/
abbrev Entry := Row UInt64 Id

/-- What the table remembers. -/
structure State where
  /-- The rows, oldest first. -/
  rows : List Entry
  /-- The number of the next handle. -/
  next : UInt64
  deriving DecidableEq

/-- How many rows the firmware keeps room for. -/
def entries : Nat := 512

/-- What a call answers, with the reason if it is refused. -/
inductive Answer where
  /-- It was done. -/
  | done
  /-- A handle was made. -/
  | created (handle : UInt64)
  /-- The protocol's interface. -/
  | found (interface : Nat)
  /-- The handle is not open. -/
  | unknown
  /-- The handle is open, and the protocol, or this interface of it, is not on it. -/
  | missing
  /-- The protocol is on the handle already. -/
  | taken
  /-- There is no room, or no number is left. -/
  | full
  deriving DecidableEq, Repr

/-- The answer in the words of the promises. -/
def Answer.reply : Answer → Reply UInt64
  | .done => .done
  | .created h => .created h
  | .found interface => .found interface
  | .unknown => .invalidParameter
  | .missing | .taken | .full => .refused

/-- Whether a row is this protocol on this handle. -/
def names (h : UInt64) (id : Id) (r : Entry) : Bool := r.handle = h ∧ r.id = id

/-- Whether a protocol is on the handle. -/
def State.opened (s : State) (h : UInt64) : Bool := s.rows.any (·.handle = h)

/-- What is wrong if a protocol was not found on a handle. -/
def State.lacks (s : State) (h : UInt64) : Answer := if s.opened h then .missing else .unknown

/-- An empty table. -/
def fresh : State := ⟨[], 1⟩

/-- One call, in a table with room for so many rows. -/
def step (room : Nat) (s : State) : Call UInt64 Id → State × Answer
  | .create id interface =>
    if s.next + 1 = 0 ∨ room ≤ s.rows.length then (s, .full)
    else (⟨s.rows ++ [⟨s.next, id, interface⟩], s.next + 1⟩, .created s.next)
  | .install h id interface =>
    if s.rows.any (names h id) then (s, .taken)
    else if !s.opened h then (s, .unknown)
    else if room ≤ s.rows.length then (s, .full)
    else ({ s with rows := s.rows ++ [⟨h, id, interface⟩] }, .done)
  | .uninstall h id interface =>
    match s.rows.findIdx? (· = ⟨h, id, interface⟩) with
    | some i => ({ s with rows := s.rows.eraseIdx i }, .done)
    | none => (s, s.lacks h)
  | .replace h id old new =>
    match s.rows.findIdx? (· = ⟨h, id, old⟩) with
    | some i => ({ s with rows := s.rows.set i ⟨h, id, new⟩ }, .done)
    | none => (s, s.lacks h)
  | .find h id =>
    match s.rows.find? (names h id) with
    | some r => (s, .found r.interface)
    | none => (s, s.lacks h)

end LeanBoot.Spec.Handles

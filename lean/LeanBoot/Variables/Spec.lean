-- SPDX-License-Identifier: MIT

/-!
# Variables: what the core must answer

The store is a list of variables, the oldest first. One that is written again goes to the end.

**Room is counted in words of eight bytes.** A variable takes five words, then those of its name
and those of its data. Three numbers follow from the memory that the store has: one variable takes
at most a third of it, and all together take at most what is left without that third. So while a
variable is replaced, the old and the new one fit side by side.
-/

namespace LeanBoot.Spec.Variables

/-- A vendor's GUID, as the two 64-bit words it is in memory. -/
abbrev Id := UInt64 × UInt64

/-- A variable. -/
structure Entry where
  /-- Whose it is. -/
  vendor : Id
  /-- The bytes of its name in UCS-2, without the 0 at the end. -/
  name : List UInt8
  /-- UEFI's attributes, as they were given. -/
  attributes : UInt64
  /-- What it holds. -/
  data : List UInt8
  deriving DecidableEq

/-- What the store remembers. -/
structure State where
  /-- The variables, oldest first. -/
  entries : List Entry
  /-- Whether boot services have ended. -/
  ended : Bool
  deriving DecidableEq

/-- An empty store. -/
def fresh : State := ⟨[], false⟩

/-- How many words some bytes take. -/
def wordsFor (bytes : Nat) : Nat := (bytes + 7) / 8

/-- How many words a variable takes. -/
def Entry.size (e : Entry) : Nat := 5 + wordsFor e.name.length + wordsFor e.data.length

/-- How many words some variables take. -/
def total (entries : List Entry) : Nat := (entries.map Entry.size).sum

/-- The most words of one variable, in a memory of so many. -/
def largest (room : Nat) : Nat := room / 3

/-- The most words of all variables. -/
def capacity (room : Nat) : Nat := room - largest room

/-- Whether the operating system can read it once boot services end: `EFI_VARIABLE_RUNTIME_ACCESS`. -/
def Entry.runtime (e : Entry) : Bool := e.attributes.toNat / 4 % 2 = 1

/-- Whether it stays over a restart and the operating system can read it. It has exactly the three attributes
`EFI_VARIABLE_NON_VOLATILE`, `EFI_VARIABLE_BOOTSERVICE_ACCESS` and `EFI_VARIABLE_RUNTIME_ACCESS`. -/
def Entry.lasting (e : Entry) : Bool := e.attributes = 7

/-- Whether it can be seen now. -/
def State.shows (s : State) (e : Entry) : Bool := !s.ended || e.runtime

/-- Whether it is the one with this name. -/
def Entry.is (e : Entry) (vendor : Id) (name : List UInt8) : Bool := e.vendor = vendor ∧ e.name = name

/-- The answer to a write. -/
inductive Answer where
  /-- It was done. -/
  | done
  /-- There is no such variable to take away. -/
  | missing
  /-- It has other attributes. -/
  | different
  /-- It is too large, or there is no room. -/
  | full
  /-- Boot services have ended, and it is not one that can change then. -/
  | ended
  deriving DecidableEq, Repr

/-- Whether a write takes a variable away. -/
def removes (more : Bool) (new : Entry) : Bool := !more ∧ (new.data = [] ∨ new.attributes.toNat / 2 % 4 = 0)

/-- `SetVariable`, whether or not boot services have ended. Without bytes, or with neither of the attributes that let anybody read it, it takes
the variable away. With `more`, the bytes go after those that are there. -/
def place (room : Nat) (s : State) (more : Bool) (new : Entry) : State × Answer :=
  let old := s.entries.find? (·.is new.vendor new.name)
  let others := s.entries.filter fun e => !e.is new.vendor new.name
  if removes more new then
    if old.isSome then ({ s with entries := others }, .done) else (s, .missing)
  else if new.data = [] then (s, .done)
  else if old.any (·.attributes ≠ new.attributes) then (s, .different)
  else
    let before := if more then (old.map (·.data)).getD [] else []
    let whole := { new with data := before ++ new.data }
    if largest room < whole.size ∨ capacity room < total others + whole.size then (s, .full)
    else ({ s with entries := others ++ [whole] }, .done)

/-- Whether boot services have ended and forbid a write. From then on only lasting variables change: one that
is there must be lasting, and so must the one that comes in its place. -/
def State.forbids (s : State) (more : Bool) (new : Entry) : Bool :=
  s.ended ∧ ((s.entries.find? (·.is new.vendor new.name)).any (!·.lasting) ∨ !removes more new ∧ !new.lasting)

/-- `SetVariable`. -/
def write (room : Nat) (s : State) (more : Bool) (new : Entry) : State × Answer :=
  if s.forbids more new then (s, .ended) else place room s more new

/-- `GetVariable`: the variable, if there is one that can be seen. -/
def State.find (s : State) (vendor : Id) (name : List UInt8) : Option Entry :=
  s.entries.find? fun e => e.is vendor name && s.shows e

/-- `GetNextVariableName`: the first variable that can be seen after the one with this name. Without a
name it is the first of all. The outer `none` says that there is no variable with this name. -/
def State.next (s : State) (vendor : Id) (name : List UInt8) : Option (Option Entry) :=
  if name = [] then some (s.entries.find? s.shows)
  else match s.entries.findIdx? fun e => e.is vendor name && s.shows e with
    | none => none
    | some i => some ((s.entries.drop (i + 1)).find? s.shows)

/-- Boot services end. -/
def State.close (s : State) : State := { s with ended := true }

end LeanBoot.Spec.Variables

/-!
# Variables as words

How the store keeps its variables, and how they are on a disk (`LeanBoot.SavedVariables.Spec`).
-/

namespace LeanBoot.Core.Variables

open LeanBoot.Spec.Variables

/-- Eight digits of base 256 as a number. -/
def digits (f : Nat → Nat) : Nat :=
  f 0 + f 1 * 256 + f 2 * 65536 + f 3 * 16777216 + f 4 * 4294967296 + f 5 * 1099511627776 +
    f 6 * 281474976710656 + f 7 * 72057594037927936

/-- Byte `i` of a list, or 0 after its end. -/
def byteAt (l : List UInt8) (i : Nat) : Nat := (l.getD i 0).toNat

/-- Word `j` of some bytes. -/
def packed (l : List UInt8) (j : Nat) : UInt64 := .ofNat (digits fun k => byteAt l (8 * j + k))

/-- Some bytes as words. -/
def pack (l : List UInt8) : List UInt64 := (List.range (wordsFor l.length)).map (packed l)

/-- A variable as words. -/
def encode (e : Entry) : List UInt64 :=
  [e.vendor.1, e.vendor.2, .ofNat e.name.length, .ofNat e.data.length, e.attributes] ++
    (pack e.name ++ pack e.data)

/-- All variables as words. -/
def encodeAll (l : List Entry) : List UInt64 := l.flatMap encode

end LeanBoot.Core.Variables

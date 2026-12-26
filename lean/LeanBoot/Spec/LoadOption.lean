-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# Load options: what the core must answer

A variable `Boot####` holds an `EFI_LOAD_OPTION` (UEFI 2.11, section 3.1.3): 32 bits of attributes,
the 16-bit size of a list of device paths, a description that ends with a 0, the list, and then bytes
for the program. The first path of the list says what to start.

An option is **damaged** if one of these does not end inside the variable, or if the first path does
not end inside the list. An intact one is **off** if it is not marked active, or if it is an
application that the boot manager must not start by itself.
-/

namespace LeanBoot.Spec.LoadOption

/-- What an option says. -/
inductive Answer where
  /-- It is damaged. -/
  | damaged
  /-- It must not be started. -/
  | off
  /-- It starts what the first range names, and gives it the bytes of the second. -/
  | starts (path options : Span)
  deriving DecidableEq, Repr

/-- The unit of the description that is its 0. -/
def ending (b : Bytes) : Option Nat :=
  (List.range ((b.size - 6) / 2)).find? fun k => b.little (6 + 2 * k) 2 = 0

/-- How long the first path is, of a list of `length` bytes at `start`. A node has its kind, its
subkind and its size of 16 bits, and the last one is `7f ff 04 00`. `at_` is where to go on. -/
def pathLength (b : Bytes) (start length : Nat) : (nodes at_ : Nat) → Option Nat
  | 0, _ => none
  | nodes + 1, at_ =>
    let size := b.little (start + at_ + 2) 2
    if length < at_ + 4 ∨ size < 4 ∨ length < at_ + size then none
    else if b.little (start + at_) 2 = 0xff7f then if size = 4 then some (at_ + 4) else none
    else pathLength b start length nodes (at_ + size)

/-- Whether an option is active, and one to boot (the category in bits 8 to 12 is 0). -/
def boots (b : Bytes) : Bool := b.little 0 4 % 2 = 1 ∧ b.little 0 4 / 256 % 32 = 0

/-- Reads an option. -/
def read (b : Bytes) : Answer :=
  match ending b with
  | none => .damaged
  | some k =>
    let start := 8 + 2 * k
    let length := b.little 4 2
    if b.size < start + length then .damaged
    else match pathLength b start length (length / 4 + 1) 0 with
      | none => .damaged
      | some path =>
        if boots b then .starts ⟨start, path⟩ ⟨start + length, b.size - (start + length)⟩ else .off

end LeanBoot.Spec.LoadOption

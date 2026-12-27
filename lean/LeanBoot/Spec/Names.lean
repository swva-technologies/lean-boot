-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# Directories: what the core must answer

A FAT directory is a list of slots of 32 bytes, as Microsoft's "FAT: General Overview of On-Disk
Format" (version 1.03) describes them. An entry is one slot. Its long name, if it has one, is in
the slots before it, the start of the name nearest to it.

* `next` finds the next entry from a slot on and says all that is known of it.
* `same` compares a name with an entry's two names, and does not tell capitals from small letters.
-/

namespace LeanBoot.Spec.Names

/-- The first of the numbers from `x` on, `most` of them, that has the property, or the one after
them. -/
def first (p : Nat → Bool) : (most x : Nat) → Nat
  | 0, x => x
  | most + 1, x => if p x then x else first p most (x + 1)

/-! ## Entries -/

/-- What slot `k` is. -/
def attributes (b : Bytes) (k : Nat) : Nat := (b.byte (32 * k + 11)).toNat

/-- Whether slot `k` is an entry that was asked for: a file or a directory, or the volume's
label. It is not one that was deleted, and not a part of a long name. -/
def wanted (b : Bytes) (label : Bool) (k : Nat) : Bool :=
  (b.byte (32 * k)).toNat ≠ 0xe5 ∧ attributes b k % 64 ≠ 15 ∧
    (attributes b k / 8 % 2 = 1 ↔ label = true)

/-- Whether the directory ends before slot `k`. -/
def ends (b : Bytes) (k : Nat) : Bool := b.byte (32 * k) = 0

/-- The next entry from slot `k` on. -/
def find (b : Bytes) (label : Bool) (k : Nat) : Option Nat :=
  let slots := b.size / 32
  let at_ := first (fun k => ends b k || wanted b label k) (slots - k) k
  if at_ < slots ∧ ends b at_ = false then some at_ else none

/-! ## Long names -/

/-- The checksum of a short name, by which its long name knows it. -/
def checksum (b : Bytes) (k : Nat) : Nat :=
  (List.range 11).foldl (fun s i => (s % 2 * 128 + s / 2 + (b.byte (32 * k + i)).toNat) % 256) 0

/-- Whether the slot `j + 1` before slot `k` is part `j` of its long name. -/
def isPart (b : Bytes) (k j : Nat) : Bool :=
  j < k ∧ attributes b (k - 1 - j) % 64 = 15 ∧
    (b.byte (32 * (k - 1 - j) + 13)).toNat = checksum b k ∧
    ((b.byte (32 * (k - 1 - j))).toNat = j + 1 ∨ (b.byte (32 * (k - 1 - j))).toNat = j + 65)

/-- Whether it is marked as the last. -/
def isLast (b : Bytes) (k j : Nat) : Bool := (b.byte (32 * (k - 1 - j))).toNat = j + 65

/-- How many parts the long name has. They have to be there up to the last, 20 at most. -/
def parts (b : Bytes) (k : Nat) : Nat :=
  let j := first (fun j => !isPart b k j || isLast b k j) 20 0
  if j < 20 ∧ isPart b k j = true then j + 1 else 0

/-- Where unit `o` of a part is in its slot. -/
def unitPlace (o : Nat) : Nat := if o < 5 then 1 + 2 * o else if o < 11 then 4 + 2 * o else 6 + 2 * o

/-- Unit `i` of the long name, in UTF-16. -/
def unit (b : Bytes) (k i : Nat) : Nat := b.little (32 * (k - 1 - i / 13) + unitPlace (i % 13)) 2

/-- How many units the long name has. It ends at a zero, if it does not fill its parts. A longer
one than the format allows is none. -/
def longLength (b : Bytes) (k : Nat) : Nat :=
  let l := first (fun i => unit b k i = 0) (13 * parts b k) 0
  if l ≤ 255 then l else 0

/-! ## Short names -/

/-- How many of some bytes are left without the spaces at the end. -/
def trimmed (b : Bytes) (place count : Nat) : Nat :=
  count - first (fun j => (b.byte (place + (count - 1 - j))).toNat ≠ 32) count 0

/-- The small letter for a capital of ASCII. -/
def lower (x : Nat) : Nat := if 65 ≤ x ∧ x ≤ 90 then x + 32 else x

/-- How long the first part of the short name is. A label has only that. -/
def baseLength (b : Bytes) (label : Bool) (k : Nat) : Nat :=
  trimmed b (32 * k) (if label then 11 else 8)

/-- How long the part after the dot is. -/
def endLength (b : Bytes) (label : Bool) (k : Nat) : Nat :=
  if label then 0 else trimmed b (32 * k + 8) 3

/-- How many units the short name has. -/
def shortLength (b : Bytes) (label : Bool) (k : Nat) : Nat :=
  baseLength b label k + if endLength b label k = 0 then 0 else 1 + endLength b label k

/-- Unit `i` of the short name. Two bits of the slot say that a part is in small letters, as
Windows writes them. A name cannot start with the mark of a deleted slot, so 5 stands for it. -/
def shortUnit (b : Bytes) (label : Bool) (k i : Nat) : Nat :=
  let case := (b.byte (32 * k + 12)).toNat
  if i < baseLength b label k then
    let x := (b.byte (32 * k + i)).toNat
    if i = 0 ∧ x = 5 then 0xe5 else if case / 8 % 2 = 1 then lower x else x
  else if i = baseLength b label k then 46
  else
    let x := (b.byte (32 * k + 7 + (i - baseLength b label k))).toNat
    if case / 16 % 2 = 1 then lower x else x

/-! ## Answers -/

/-- What is known of an entry. -/
structure Entry where
  /-- Which slot it is. -/
  slot : Nat
  /-- What it is: read-only, a directory and so on. -/
  attributes : Nat
  /-- Its first cluster. -/
  first : Nat
  /-- How many bytes a file has. -/
  size : Nat
  /-- When it was made: the time, and the date times 65,536. -/
  created : Nat
  /-- When it was last written, in the same form. -/
  written : Nat
  /-- The date it was last read. -/
  read : Nat
  /-- Its long name in UTF-16, if it has one. -/
  long : List Nat
  /-- Its short name, one unit for each byte. -/
  short : List Nat
  deriving DecidableEq, Repr

/-- All of slot `k`. Only FAT32 keeps the high half of the first cluster. -/
def entry (b : Bytes) (wide label : Bool) (k : Nat) : Entry where
  slot := k
  attributes := attributes b k
  first := b.little (32 * k + 26) 2 + if wide then b.little (32 * k + 20) 2 * 65536 else 0
  size := b.little (32 * k + 28) 4
  created := b.little (32 * k + 14) 4
  written := b.little (32 * k + 22) 4
  read := b.little (32 * k + 18) 2
  long := (List.range (longLength b k)).map (unit b k)
  short := (List.range (shortLength b label k)).map (shortUnit b label k)

/-- The next entry from slot `k` on. -/
def next (b : Bytes) (wide label : Bool) (k : Nat) : Option Entry :=
  (find b label k).map (entry b wide label)

/-- The small letter for a capital, of ASCII and of the other letters of Latin-1. -/
def fold (x : Nat) : Nat := if 65 ≤ x ∧ x ≤ 90 ∨ 192 ≤ x ∧ x ≤ 222 ∧ x ≠ 215 then x + 32 else x

/-- Whether two names are the same but for capitals. -/
def alike (a b : List Nat) : Bool := a.map fold = b.map fold

/-- Whether a name is one of an entry's two. -/
def same (name long short : List Nat) : Bool := name ≠ [] ∧ (alike name long ∨ alike name short)

end LeanBoot.Spec.Names

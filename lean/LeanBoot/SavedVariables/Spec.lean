-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec
import LeanBoot.Variables.Spec

/-!
# Variables on a disk: what the core must answer

A disk for variables starts with a mark, by which the firmware knows it. It has two places for a copy of the
variables. A copy is a list of 64-bit words, little-endian:

| Word | Holds |
|---|---|
| 0 | the CRC-32 of all the words that follow |
| 1 | the number of the copy |
| 2 | how many words the variables take |
| 3 on | the variables, as the store has them |

A copy counts only if it is exactly what the firmware writes for some variables. The newer one is that whose
number comes after the other's. The numbers go round, so there is always a next one.
-/

namespace LeanBoot.Spec.SavedVariables

open LeanBoot.Spec.Variables
open LeanBoot.Core.Variables (encode encodeAll)
open LeanBoot.SavedVariables (Kind Copy)

/-! ## Whose disk it is -/

/-- What the first bytes of a disk say. The mark is the letters `lean-boot values` and the number 1. -/
def kind (b : Bytes) : Kind :=
  if 24 ≤ b.size ∧ b.little 0 8 = 0x6f6f622d6e61656c ∧ b.little 8 8 = 0x7365756c61762074 ∧ b.little 16 8 = 1 then .ours
  else if b.slice 0 b.size = List.replicate b.size 0 then .blank
  else .foreign

/-! ## A copy -/

/-- The bytes of some words. -/
def bytesIn (words : List UInt64) : List UInt8 :=
  words.flatMap fun x => (List.range 8).map fun k => .ofNat (x.toNat / 2 ^ (k * 8))

/-- The checksum of some words. -/
def sum (words : List UInt64) : UInt64 := (Partition.crc32 (bytesIn words)).toUInt64

/-- The words of a copy after the checksum. -/
def covered (number : UInt64) (entries : List Entry) : List UInt64 :=
  number :: .ofNat (total entries) :: encodeAll entries

/-- The copy of some variables. -/
def image (number : UInt64) (entries : List Entry) : List UInt64 :=
  sum (covered number entries) :: covered number entries

/-- What the first words of some would say if they were a variable. -/
def first (words : List UInt64) : Entry where
  vendor := (words.getD 0 0, words.getD 1 0)
  name := (bytesIn (words.drop 5)).take (words.getD 2 0).toNat
  attributes := words.getD 4 0
  data := (bytesIn (words.drop (5 + wordsFor (words.getD 2 0).toNat))).take (words.getD 3 0).toNat

/-- The variables that some words are, if they are some and nothing else. Every variable takes five words or more, so
there are no more than words. -/
def decode : (most : Nat) → List UInt64 → Option (List Entry)
  | _, [] => some []
  | 0, _ => none
  | most + 1, words =>
    let e := first words
    if encode e = words.take e.size then (decode most (words.drop e.size)).map (e :: ·) else none

/-- The number and the variables of a copy, if it is a good one and its variables take no more than `room` words. -/
def read (room : Nat) (copy : Copy) : Option (UInt64 × List Entry) :=
  let used := (copy 2).toNat
  if room < used then none
  else
    let words := (List.range (used + 2)).map fun i => copy (1 + i)
    if copy 0 = sum words then (decode used (words.drop 2)).map (copy 1, ·) else none

/-- Whether a copy with the number `a` is newer than one with the number `b`, or both have the same. -/
def newer (a b : UInt64) : Bool := (a - b).toNat < 2 ^ 63

/-! ## What is saved and what is read back -/

/-- Whether a variable lasts. It is one with the attributes for that, and it has bytes and a name of whole letters that
are no zeros. With `all`, it can be one that only programs before the operating system can read. -/
def lasts (all : Bool) (e : Entry) : Bool :=
  (e.attributes = 7 ∨ all ∧ e.attributes = 3) ∧ e.name ≠ [] ∧ e.name.length % 2 = 0 ∧ e.data ≠ [] ∧
    ∀ i < e.name.length / 2, ¬ (e.name.getD (2 * i) 0 = 0 ∧ e.name.getD (2 * i + 1) 0 = 0)

/-- A store after writing the ones of some variables that last, one after the other. -/
def refill (room : Nat) (all : Bool) (s : State) (entries : List Entry) : State :=
  (entries.filter (lasts all)).foldl (fun s e => (write room s false e).1) s

/-- What the firmware remembers of the disk: where the next copy goes, and its number. -/
structure Place where
  /-- Whether it is the second of the two places. -/
  second : Bool
  /-- The number of the copy. -/
  number : UInt64
  deriving DecidableEq

/-- The variables on the disk, and where the next copy goes. The one that seems newer is looked at first, and the
other one only if that is not good. -/
def load (room : Nat) (all : Bool) (disk : LeanBoot.SavedVariables.Disk) : State × Place :=
  let one := newer (disk.first 1) (disk.second 1)
  let take := fun (second : Bool) (r : UInt64 × List Entry) =>
    (refill room all fresh r.2, Place.mk (!second) (r.1 + 1))
  match read room (disk.copy !one) with
  | some r => take (!one) r
  | none => match read room (disk.copy one) with
    | some r => take one r
    | none => (fresh, ⟨false, 1⟩)

/-- Where a store is saved, the copy that is written there, and what to remember then. -/
def save (room : Nat) (all : Bool) (place : Place) (s : State) : Bool × List UInt64 × Place :=
  (place.second, image place.number (refill room all fresh s.entries).entries, ⟨!place.second, place.number + 1⟩)

end LeanBoot.Spec.SavedVariables

-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# Partition tables: what the core must answer

A disk is divided by a GPT (UEFI 2.11, section 5.3) or a classic MBR (section 5.2.1). The core
answers four questions, each about a piece of the disk that was read:

* `headerSize`: over how many bytes a GPT header states its checksum;
* `header`: whether a block is such a header, and if so where its entries are;
* `gpt`: what the entries list;
* `mbr`: what block 0 lists.

`table` puts them together. The primary GPT comes first. Its backup is asked for only if the
primary is not valid and block 0 is not that of a disk with a classic MBR. So a disk that was
divided again by an MBR keeps its new partitions, even if the old backup is still there.

A table is **invalid** if it is not one or is damaged, and then another one may be used. It is
**refused** if it is intact and lists something that cannot be, or more than the firmware keeps
room for. Then no other is looked at.
-/

namespace LeanBoot.Spec.Partition

open LeanBoot.Partition (Disk GptCopy Reads Source crc32)

/-- Why there are no partitions from a table. -/
inductive Refusal where
  /-- This is no such table, or it is damaged. -/
  | invalid
  /-- It is one, and it is not to be believed. -/
  | refused
  deriving DecidableEq, Repr

/-- What a table's place for one partition holds. -/
structure Entry where
  /-- Its blocks. A place that is not in use has none. -/
  span : Span
  /-- What tells it from other partitions, as a device path gives it: for a GPT the
  partition's own GUID in two halves, and for an MBR the signature of the disk and 0. -/
  signature : Nat × Nat
  deriving DecidableEq, Repr

/-- A place that is not in use. -/
def Entry.unused : Entry := ⟨⟨0, 0⟩, 0, 0⟩

/-- The largest entry of a GPT that is read. Those in use have 128 bytes. -/
def largest : Nat := 512

/-- The size a GPT header states, if this block may be one. -/
def headerSize (block : Bytes) : Option Nat :=
  if block.little 0 8 = 0x5452415020494645 ∧ 92 ≤ block.little 12 4 ∧
      block.little 12 4 ≤ block.size then some (block.little 12 4)
  else none

/-- What a header says that is still needed. -/
structure Header where
  /-- The block where its entries start. -/
  place : Nat
  /-- How many there are. -/
  count : Nat
  /-- The bytes of each. -/
  each : Nat
  /-- The checksum of them all. -/
  checksum : Nat
  /-- The first block that a partition may have. -/
  low : Nat
  /-- The block after the last one that it may have. -/
  high : Nat
  deriving DecidableEq, Repr

/-- Reads a header block that was found at block `lba` of a disk with so many blocks. Its
checksum was computed beforehand. -/
def header (room blocks lba checksum : Nat) (block : Bytes) : Except Refusal Header :=
  if headerSize block = none ∨ checksum ≠ block.little 16 4 ∨ block.little 24 8 ≠ lba ∨
      block.little 84 4 < 128 then .error .invalid
  else if room < block.little 80 4 ∨ largest < block.little 84 4 then .error .refused
  else .ok {
    place := block.little 72 8
    count := block.little 80 4
    each := block.little 84 4
    checksum := block.little 88 4
    low := block.little 40 8
    high := min (block.little 48 8 + 1) blocks }

/-- The range from one block up to another, if it has a block, lies between `low` and `high`
and shares no block with those before it. -/
def fit (low high : Nat) (before : List Entry) (start stop : Nat) (signature : Nat × Nat) :
    Option Entry :=
  if low ≤ start ∧ start < stop ∧ stop ≤ high ∧
      ∀ e ∈ before, e.span.length = 0 ∨ stop ≤ e.span.start ∨ e.span.start + e.span.length ≤ start
  then some ⟨⟨start, stop - start⟩, signature⟩ else none

/-- Reads places one after the other. -/
def list (read : List Entry → Nat → Option Entry) : (count : Nat) → Option (List Entry)
  | 0 => some []
  | count + 1 => do
    let before ← list read count
    let new ← read before count
    some (before ++ [new])

/-- Entry `i` of a GPT. -/
def gptEntry (h : Header) (entries : Bytes) (before : List Entry) (i : Nat) : Option Entry :=
  let at_ := i * h.each
  if entries.little at_ 8 = 0 ∧ entries.little (at_ + 8) 8 = 0 then some .unused
  else fit h.low h.high before (entries.little (at_ + 32) 8) (entries.little (at_ + 40) 8 + 1)
    (entries.little (at_ + 16) 8, entries.little (at_ + 24) 8)

/-- What a GPT lists. The checksum of its entries was computed beforehand. -/
def gpt (h : Header) (checksum : Nat) (entries : Bytes) : Except Refusal (List Entry) :=
  if entries.size ≠ h.count * h.each ∨ checksum ≠ h.checksum then .error .invalid
  else match list (gptEntry h entries) h.count with
    | some l => .ok l
    | none => .error .refused

/-- Whether entry `i` of an MBR is in use. -/
def mbrUsed (block : Bytes) (i : Nat) : Bool :=
  block.byte (450 + 16 * i) ≠ 0 ∧ block.little (458 + 16 * i) 4 ≠ 0

/-- Entry `i` of an MBR. -/
def mbrEntry (blocks : Nat) (block : Bytes) (before : List Entry) (i : Nat) : Option Entry :=
  if mbrUsed block i then
    let start := block.little (454 + 16 * i) 4
    fit 0 blocks before start (start + block.little (458 + 16 * i) 4) (block.little 440 4, 0)
  else some .unused

/-- What a classic MBR lists. It has its signature, a partition, and none that marks the disk as
one with a GPT. -/
def mbr (room blocks : Nat) (block : Bytes) : Except Refusal (List Entry) :=
  if block.little 510 2 = 0xaa55 ∧ (∀ i < 4, block.byte (450 + 16 * i) ≠ 0xee) ∧
      ∃ i < 4, mbrUsed block i then
    if room < 4 then .error .refused
    else match list (mbrEntry blocks block) 4 with
    | some l => .ok l
    | none => .error .refused
  else .error .invalid

/-- What one copy of a GPT lists, with both checksums. -/
def copy (room : Nat) (disk : Disk) (lba : Nat) (c : GptCopy) : Except Refusal (List Entry) := do
  let h ← header room disk.blocks lba (crc32 c.checksummed).toNat c.header
  gpt h (crc32 (c.entries.slice 0 c.entries.size)).toNat c.entries

/-- What a disk lists, and by which table. -/
def table (room : Nat) (disk : Disk) (r : Reads) : Option (Source × List Entry) :=
  match copy room disk 1 r.primary with
  | .ok l => some (.primary, l)
  | .error .refused => none
  | .error .invalid => match mbr room disk.blocks r.mbr with
    | .ok l => some (.mbr, l)
    | .error .refused => none
    | .error .invalid => match copy room disk (disk.blocks - 1) r.backup with
      | .ok l => some (.backup, l)
      | .error _ => none

end LeanBoot.Spec.Partition

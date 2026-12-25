-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Rows
import LeanBoot.Core.Text

/-!
# Partition tables: the code that runs

The answers are in the caller's words, and so is what has to be remembered from the header to
the entries:

| Word | Holds |
|---|---|
| 0 | the status: 0 accepted, 1 invalid, 2 refused. Of `size`: the size of the header, or 0 |
| 1 | the block where the entries of a GPT start |
| 2 | how many bytes they have |
| 3 | how many entries there are |
| 4 | the bytes of each |
| 5 | the checksum of them all |
| 6, 7 | the first block that a partition may have, and the one after the last |
| 32 on | the entries, 4 words each: first block, blocks, signature in two halves |

`LeanBoot.Refinement.Partition` proves that this answers what `LeanBoot.Spec.Partition` says.
-/

namespace LeanBoot.Core.Partition

variable {n w : UInt64}

open Mem (word put)
open Rows

/-- The number of 32 bits at `i`. -/
def load (t : @& Input n) (i : UInt64) : UInt64 := t.word i

/-- The number of 64 bits at `i`. -/
def long (t : @& Input n) (i : UInt64) : UInt64 := load t i + load t (i + 4) * 4294967296

/-- The size that a GPT header states, or 0 if this block is none. -/
def headerSize (t : @& Input n) : UInt64 :=
  let size := load t 12
  if long t 0 = 0x5452415020494645 ∧ 92 ≤ size ∧ size ≤ n then size else 0

/-- Reads a header that was found at block `lba` and has this checksum. -/
def header (t : @& Input n) (blocks lba checksum : UInt64) (m : Mem w) : Mem w :=
  let count := load t 80
  let each := load t 84
  if headerSize t = 0 ∨ checksum ≠ load t 16 ∨ long t 24 ≠ lba ∨ each < 128 then put m 0 1
  else if slots w < count ∨ 512 < each then put m 0 2
  else
    let last := long t 48
    let m := put (put (put (put m 0 0) 1 (long t 72)) 2 (count * each)) 3 count
    put (put (put (put m 4 each) 5 (load t 88)) 6 (long t 40))
      7 (if last < blocks then last + 1 else blocks)

/-- Looks for an entry before `i` that shares a block with this range. Then the table is
refused. -/
def apart (i start stop : UInt64) (m : Mem w) : Mem w :=
  loop i 0 m fun j m =>
    if h : j < slots w then
      let first := part m j 0 h
      let length := part m j 1 h
      if length = 0 ∨ stop ≤ first ∨ first + length ≤ start then .again (j + 1) m
      else .stop (put m 0 2)
    else .stop m

/-- Writes entry `i`, unless it is refused. -/
def add (m : Mem w) (i start stop low high : UInt64) (h : i < slots w) : Mem w :=
  if word m 6 ≤ start ∧ start < stop ∧ stop ≤ word m 7 then
    apart i start stop (write m i start (stop - start) low high h)
  else put m 0 2

/-- Reads entry `i` of a GPT. One that ends in the last block there can be is refused, since
the block after it is 0. -/
def gptEntry (t : @& Input n) (i : UInt64) (m : Mem w) (h : i < slots w) : Mem w :=
  let at_ := i * word m 4
  if long t at_ = 0 ∧ long t (at_ + 8) = 0 then write m i 0 0 0 0 h
  else add m i (long t (at_ + 32)) (long t (at_ + 40) + 1) (long t (at_ + 16))
    (long t (at_ + 24)) h

/-- Reads the entries of the GPT whose header was read before, unless that was refused. They
have this checksum. -/
def gpt (t : @& Input n) (checksum : UInt64) (m : Mem w) : Mem w :=
  if word m 0 ≠ 0 then m
  else if n ≠ word m 2 ∨ checksum ≠ word m 5 then put m 0 1
  else loop (word m 3) 0 m fun i m =>
    if h : i < slots w then
      let m := gptEntry t i m h
      if word m 0 = 0 then .again (i + 1) m else .stop m
    else .stop (put m 0 2)

/-- The type of entry `i` of an MBR. -/
@[inline] def kind (t : @& Input n) (i : UInt64) : UInt64 := t.at (450 + 16 * i)

/-- How many blocks it has. -/
@[inline] def length (t : @& Input n) (i : UInt64) : UInt64 := load t (458 + 16 * i)

/-- Reads entry `i` of an MBR. -/
def mbrEntry (t : @& Input n) (i : UInt64) (m : Mem w) (h : i < slots w) : Mem w :=
  if kind t i ≠ 0 ∧ length t i ≠ 0 then
    let start := load t (454 + 16 * i)
    add m i start (start + length t i) (load t 440) 0 h
  else write m i 0 0 0 0 h

/-- Whether entry `i` lets this be a classic MBR: it does not mark a GPT. -/
@[inline] def noGpt (t : @& Input n) (i : UInt64) : Bool := kind t i ≠ 0xee

/-- Whether entry `i` is in use. -/
@[inline] def used (t : @& Input n) (i : UInt64) : Bool := kind t i ≠ 0 ∧ length t i ≠ 0

/-- Whether this block is a classic MBR. -/
def isMbr (t : @& Input n) : Bool :=
  t.half 510 = 0xaa55 && noGpt t 0 && noGpt t 1 && noGpt t 2 && noGpt t 3 &&
    (used t 0 || used t 1 || used t 2 || used t 3)

/-- Reads block 0 of a disk with so many blocks. -/
def mbr (t : @& Input n) (blocks : UInt64) (m : Mem w) : Mem w :=
  if isMbr t then
    if slots w < 4 then put m 0 2
    else loop 4 0 (put (put (put (put m 0 0) 3 4) 6 0) 7 blocks) fun i m =>
      if h : i < slots w then
        let m := mbrEntry t i m h
        if word m 0 = 0 then .again (i + 1) m else .stop m
      else .stop (put m 0 2)
  else put m 0 1

/-! ## As the caller calls them -/

/-- Tells over how many bytes of this block a GPT header has its checksum. -/
@[export lean_boot_gpt_size]
def sizeCall (n w : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (put m 0 (headerSize t))

/-- Reads a GPT header. -/
@[export lean_boot_gpt_header]
def headerCall (n w blocks lba checksum : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (header t blocks lba checksum m)

/-- Reads the entries of the GPT whose header was read by the call before. -/
@[export lean_boot_gpt_entries]
def entriesCall (n w checksum : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (gpt t checksum m)

/-- Reads a classic MBR. -/
@[export lean_boot_mbr]
def mbrCall (n w blocks : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (mbr t blocks m)

end LeanBoot.Core.Partition

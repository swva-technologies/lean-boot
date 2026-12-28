-- SPDX-License-Identifier: MIT
import LeanBoot.Crc32.Impl
import LeanBoot.HashList.Impl
import LeanBoot.Variables.Impl

/-!
# Variables on a disk: the code that runs

A copy is in words like those of the store, so that one is made by the calls of the store, and what is
in one is found as in the store. The words before the variables, which the store leaves alone, are the
first of a copy:

| Word | Holds |
|---|---|
| 0 | the answer: 1 for yes, else 0 |
| 1 | the place of the variable that was found, counted from word 32 on |
| 2 | how many words the variables take |
| 4 | 1 if a variable was found, else 0 |
| 5 | the checksum so far, or whether a variable lasts |
| 6 | the place after the variable that was found |
| 7 | how far the variables have been looked at |
| 29 | on the disk: the checksum of all that follows |
| 30 | on the disk: the number of the copy |
| 31 | on the disk: how many words the variables take |
| 32 on | the variables |

`LeanBoot.SavedVariables.Refinement` proves that this answers what `LeanBoot.SavedVariables.Spec` says.
-/

namespace LeanBoot.Core.SavedVariables

variable {n w : UInt64}

open Mem (word put)
open HashList (long)
open Variables (load wordsOf sizeAt)

/-! ## Whose disk it is -/

/-- Whether some bytes start with the mark. -/
@[inline] def marked (t : @& Input n) : Bool :=
  24 ≤ n ∧ long t 0 = 0x6f6f622d6e61656c ∧ long t 8 = 0x7365756c61762074 ∧ long t 16 = 1

/-- Whether some bytes start with the mark, are all zeros, or neither. -/
def kind (t : @& Input n) (m : Mem w) : Mem w :=
  if marked t then put m 0 1
  else loop n 0 (put m 0 2) fun i m => if t.at i = 0 then .again (i + 1) m else .stop (put m 0 0)

/-- Leaves 1 for bytes that start with the mark, 2 for zeros only, and else 0. -/
@[export lean_boot_saved_kind]
def kindCall (n w : UInt64) (t : Input n) (m : Mem w) : Mem w := Mem.after t (kind t m)

/-! ## The checksum -/

/-- Word `i` of the memory, or 0 if there is none. -/
@[inline] def cell (m : @& Mem w) (i : UInt64) : UInt64 :=
  if h : i < w then m.get i (UInt64.lt_iff_toNat_lt.mp h) else 0

/-- Goes on with a checksum for the byte of a word that starts at a bit. -/
@[inline] def eat (c x at_ : UInt64) : UInt64 := Crc32.step c (x >>> at_ % 256)

/-- Goes on with a checksum for the eight bytes of a word. -/
def eatWord (c x : UInt64) : UInt64 :=
  eat (eat (eat (eat (eat (eat (eat (eat c x 0) x 8) x 16) x 24) x 32) x 40) x 48) x 56

/-- Leaves the checksum of `count` words from word 30 on in word 5. -/
def sum (count : UInt64) (m : Mem w) : Mem w :=
  let m := loop count 0 (put m 5 0xffffffff) fun i m =>
    .again (i + 1) (put m 5 (eatWord (word m 5) (cell m (30 + i))))
  put m 5 (word m 5 ^^^ 0xffffffff)

/-- Makes a copy of a store: puts its number, its size and its checksum before the variables. -/
@[export lean_boot_saved_stamp]
def stamp (w number : UInt64) (m : Mem w) : Mem w :=
  let used := word m 2
  let m := sum (used + 2) (put (put m 30 number) 31 used)
  let c := word m 5
  put m 29 c

/-! ## Looking at a copy -/

/-- Whether the last of the words for some bytes at `p` has zeros after them. -/
@[inline] def tidy (m : @& Mem w) (p bytes : UInt64) : Bool :=
  bytes % 8 = 0 ∨ load m (p + bytes / 8) >>> (bytes % 8 * 8) = 0

/-- Whether there is a whole variable at `p`, among the first `used` words, of which there are fewer than 2^60. -/
def whole (m : @& Mem w) (used p : UInt64) : Bool :=
  let left := used - p
  let name := load m (p + 2)
  let data := load m (p + 3)
  5 ≤ left ∧ name ≤ left * 8 ∧ data ≤ left * 8 ∧ 5 + wordsOf name + wordsOf data ≤ left ∧
    tidy m (p + 5) name ∧ tidy m (p + 5 + wordsOf name) data

/-- Goes from one variable to the next, and leaves how far that went in word 7. -/
def follow (used : UInt64) (m : Mem w) : Mem w :=
  loop used 0 (put m 7 0) fun p m =>
    if p < used ∧ whole m used p then
      let next := p + sizeAt m p
      .again next (put m 7 next)
    else .stop m

/-- Whether the words from 29 on, which may hold anything, are a good copy. If they are, the memory is a store
with its variables. -/
@[export lean_boot_saved_check]
def check (w : UInt64) (m : Mem w) : Mem w :=
  let used := word m 31
  if 0x1000000000000000 ≤ w ∨ w - 32 < used then put m 0 0
  else
    let m := sum (used + 2) m
    if word m 5 ≠ word m 29 then put m 0 0
    else
      let m := follow used m
      if word m 7 ≠ used then put m 0 0
      else put (put (put m 2 used) 3 0) 0 1

/-- Leaves in word 0 whether the copy with the number in word 0 is newer than that with the one in word 1, or
both have the same. Numbers go on with 0 after the largest one. -/
@[export lean_boot_saved_newer]
def newer (w : UInt64) (m : Mem w) : Mem w :=
  if word m 0 - word m 1 < 0x8000000000000000 then put m 0 1 else put m 0 0

/-! ## Which variables last -/

/-- Whether a letter of a name, that at byte `i` in a word, is there or not one of the `n` bytes. -/
@[inline] def letter (x n i at_ : UInt64) : Bool := n ≤ i ∨ x >>> at_ % 65536 ≠ 0

/-- Whether the letters in word `j` of a name of `n` bytes, which is `x`, are no zeros. -/
def letters (x n j : UInt64) : Bool :=
  letter x n (8 * j) 0 && letter x n (8 * j + 2) 16 && letter x n (8 * j + 4) 32 && letter x n (8 * j + 6) 48

/-- Leaves whether the variable at `p` lasts in word 5. -/
def lasts (all p : UInt64) (m : Mem w) : Mem w :=
  let name := load m (p + 2)
  let attributes := load m (p + 4)
  if (attributes = 7 ∨ all = 1 ∧ attributes = 3) ∧ name ≠ 0 ∧ name % 2 = 0 ∧ load m (p + 3) ≠ 0 then
    loop (wordsOf name) 0 (put m 5 1) fun j m =>
      if letters (load m (p + 5 + j)) name j then .again (j + 1) m else .stop (put m 5 0)
  else put m 5 0

/-- Searches for the first variable from `p` on that lasts. With `all` 1, those count that only programs before
the operating system can read. Works on a store and on a good copy. -/
@[export lean_boot_saved_next]
def next (w all p : UInt64) (m : Mem w) : Mem w :=
  let m := loop (word m 2) p (put m 4 0) fun p m =>
    if p < word m 2 then
      let m := lasts all p m
      if word m 5 = 1 then .stop (put (put m 4 1) 1 p)
      else
        let next := p + sizeAt m p
        .again next m
    else .stop m
  let p := word m 1
  let after := p + sizeAt m p
  put m 6 after

end LeanBoot.Core.SavedVariables

-- SPDX-License-Identifier: MIT
import LeanBoot.Text.Impl

/-!
# What is hashed of a program: the code that runs

Word 0 is 1 if the file is refused, and else 0. Words 1 to 4 are then the places that divide it: the
checksum, the entry for the signatures, the end of that entry, and the signatures.
-/

namespace LeanBoot.Core.Authenticode

variable {n w : UInt64}

open Mem (word put)

/-- Writes an answer that is no refusal. -/
@[inline] def answer (m : Mem w) (checksum entry rest stop : UInt64) : Mem w :=
  let m := put m 0 0
  let m := put m 1 checksum
  let m := put m 2 entry
  let m := put m 3 rest
  put m 4 stop

/-- Finds the places. -/
def places (t : @& Input n) (m : Mem w) : Mem w :=
  let header := t.word 0x3c
  if n < header + 136 ∨ t.half (header + 24) ≠ 0x20b then put m 0 1
  else if t.word (header + 132) ≤ 4 then answer m (header + 88) n n n
  else if n < header + 176 then put m 0 1
  else
    let start := t.word (header + 168)
    let length := t.word (header + 172)
    if length = 0 then answer m (header + 88) (header + 168) (header + 176) n
    else if header + 176 ≤ start ∧ start + length = n then
      answer m (header + 88) (header + 168) (header + 176) start
    else put m 0 1

/-- Finds the places that divide the file in `n` bytes. What the words held does not matter. -/
@[export lean_boot_authenticode_places]
def placesCall (n w : UInt64) (t : Input n) (m : Mem w) : Mem w := Mem.after t (places t m)

end LeanBoot.Core.Authenticode

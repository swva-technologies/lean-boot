-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Rows
import LeanBoot.Core.Text

/-!
# Program loader: the code that runs

The answers and what has to be remembered are in the caller's words:

| Word | Holds |
|---|---|
| 0 | the status. Opening: 0 done, 1 foreign, 2 malformed, 3 writable code, 4 too many. Relocations: 0 a word, 1 finished, 2 malformed |
| 1 | how many pages the program takes |
| 2, 3 | where to start it, and the address it was linked for |
| 4 | its subsystem |
| 5 | how many parts there are |
| 6 to 9 | the place in the table of relocations: next, end of the block, end of the table, address |
| 10 | the page after the last part |
| 11 | 1 once a part holds the start of the program |
| 12 | where the table of relocations is in the file, plus 1, or 0 |
| 13 | the word to relocate |
| 14 | of how many pages its start has to be a multiple |
| 32 on | the parts, 4 words each: place in the file, length, first page, `4 * pages + access` |

An access is 0 for constants, 1 for data and 2 for code. `LeanBoot.Refinement.Loader` proves
that this answers what `LeanBoot.Spec.Loader` says.
-/

namespace LeanBoot.Core.Loader

variable {n w : UInt64}

open Mem (word put)
open Rows

/-- The number of 32 bits at `i`. -/
def load (t : @& Input n) (i : UInt64) : UInt64 := t.word i

/-- The whole pages that so many bytes need. -/
@[inline] def up (bytes : UInt64) : UInt64 := (bytes + 4095) / 4096

/-- Writes part `i`, and notes whether it holds the start of the program or gives the table
of relocations, which is `length` bytes at `address`. -/
def add (m : Mem w) (i place held first pages access entry address length : UInt64)
    (h : i < slots w) : Mem w :=
  let m := put (write m i place held first (4 * pages + access) h) 10 (first + pages)
  let page := entry / 4096
  let m := if access = 2 ∧ first ≤ page ∧ page < first + pages then put m 11 1 else m
  let start := 4096 * first
  if start ≤ address ∧ address + length ≤ start + held then
    put m 12 (place + (address - start) + 1)
  else m

/-- Reads the section whose header is at `header`, as part `i`. A status other than 0 says
why it is refused. -/
def section_ (t : @& Input n) (header i entry address length : UInt64) (m : Mem w) : Mem w :=
  if h : i < slots w then
    let stated := load t (header + 8)
    let at_ := load t (header + 12)
    let raw := load t (header + 16)
    let place := load t (header + 20)
    let flags := load t (header + 36)
    let size := if stated = 0 then raw else stated
    let held := if raw ≤ size then raw else size
    let written := flags / 2147483648 % 2
    let executed := flags / 536870912 % 2
    if size = 0 then add m i 0 0 (word m 10) 0 0 entry address length h
    else if written = 1 ∧ executed = 1 then put m 0 3
    else if at_ % 4096 = 0 ∧ word m 10 ≤ at_ / 4096 ∧ at_ / 4096 + up size ≤ word m 1 ∧
        (held = 0 ∨ place + held ≤ n) then
      add m i (if held = 0 then 0 else place) held (at_ / 4096) (up size)
        (if written = 1 then 1 else if executed = 1 then 2 else 0) entry address length h
    else put m 0 2
  else put m 0 4

/-- Reads every section. -/
def sections (t : @& Input n) (table count entry address length : UInt64) (m : Mem w) : Mem w :=
  loop count 0 m fun x m =>
    let m := section_ t (table + 40 * x) (x + 1) entry address length m
    if word m 0 = 0 then .again (x + 1) m else .stop m

/-- Ends opening, once every section was read: the start must be in executable memory, and
the table of relocations in the file. -/
def settle (m : Mem w) (count entry length : UInt64) : Mem w :=
  if word m 0 = 0 then
    if entry % 4 = 0 ∧ word m 11 = 1 then
      let m := put m 5 (count + 1)
      if length = 0 then m
      else
        let at_ := word m 12
        if at_ = 0 then put m 0 2
        else put (put (put m 6 (at_ - 1)) 7 (at_ - 1)) 8 (at_ - 1 + length)
    else put m 0 2
  else m

/-- Before anything is known. -/
def clear (m : Mem w) : Mem w :=
  put (put (put (put (put (put (put (put (put m 0 0) 1 0) 6 0) 7 0) 8 0) 9 0) 10 0) 11 0) 12 0

/-- Reads the parts of a program whose headers make sense. -/
def body (t : @& Input n) (optional table count size headers : UInt64) (m : Mem w) : Mem w :=
  if h : 0 < slots w then
    let entry := load t (optional + 16)
    let many := 5 < load t (optional + 108)
    let address := if many then load t (optional + 152) else 0
    let length := if many then load t (optional + 156) else 0
    let m := put (put (put (put (put m 1 (up size)) 2 entry)
      3 (load t (optional + 24) + 4294967296 * load t (optional + 28))) 4 (t.half (optional + 68)))
      14 (up (load t (optional + 32)))
    let m := add m 0 0 headers 0 (up headers) 0 entry address length h
    settle (sections t table count entry address length m) count entry length
  else put m 0 4

/-- Reads a program's headers and sections. -/
def openProgram (t : @& Input n) (m : Mem w) : Mem w :=
  let m := clear m
  let signature := load t 60
  let optional := signature + 24
  let count := t.half (signature + 6)
  let optionalSize := t.half (signature + 20)
  let table := optional + optionalSize
  let size := load t (optional + 56)
  let headers := load t (optional + 60)
  let subsystem := t.half (optional + 68)
  if t.half 0 ≠ 0x5a4d ∨ load t signature ≠ 0x4550 ∨ t.half (signature + 4) ≠ 0xaa64 ∨
      t.half optional ≠ 0x20b ∨ t.half (signature + 22) % 2 = 1 ∨
      (subsystem ≠ 10 ∧ subsystem ≠ 11) then put m 0 1
  else if optionalSize < 112 ∨ (5 < load t (optional + 108) ∧ optionalSize < 160) ∨
      headers < table + 40 * count ∨ n < headers ∨ up size < up headers then put m 0 2
  else if slots w < count + 1 then put m 0 4
  else body t optional table count size headers m

/-- Goes on to the next word to relocate, from the place in words 6 to 9. -/
def walk (t : @& Input n) (m : Mem w) : Mem w :=
  loop (word m 8 - word m 6 + 1) 0 (put m 0 2) fun x m =>
    let at_ := word m 6
    if at_ = word m 7 then
      if at_ = word m 8 then .stop (put m 0 1)
      else
        let size := load t (at_ + 4)
        if 8 ≤ size ∧ size % 2 = 0 ∧ at_ + size ≤ word m 8 then
          .again x (put (put (put m 9 (load t at_)) 7 (at_ + size)) 6 (at_ + 8))
        else .stop m
    else
      let entry := t.half at_
      let offset := word m 9 + entry % 4096
      if entry / 4096 = 0 then .again x (put m 6 (at_ + 2))
      else if entry / 4096 = 10 ∧ offset + 8 ≤ 4096 * word m 1 then
        .stop (put (put (put m 6 (at_ + 2)) 13 offset) 0 0)
      else .stop m

/-! ## As the caller calls them -/

/-- Reads the program in `n` bytes. What the words held does not matter. -/
@[export lean_boot_loader_open]
def openCall (n w : UInt64) (t : Input n) (m : Mem w) : Mem w := Mem.after t (openProgram t m)

/-- Finds the next word to relocate, after a call that opened the same bytes. -/
@[export lean_boot_loader_next]
def nextCall (n w : UInt64) (t : Input n) (m : Mem w) : Mem w := Mem.after t (walk t m)

end LeanBoot.Core.Loader

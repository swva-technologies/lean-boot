-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Rows

/-!
# Handles and protocols: the code that runs

The table and what a call has to remember are in the caller's words:

| Word | Holds |
|---|---|
| 0 | the status: 0 done, 1 unknown handle, 2 missing, 3 taken, 4 full |
| 1 | the handle that was made, or the interface that was found |
| 2 | how many rows there are |
| 3 | the number of the next handle |
| 5 | what the last search found: the place of a row, plus 1, or 0 |
| 32 on | the rows in order, 4 words each: handle, the two words of a GUID, interface |

`LeanBoot.Refinement.Handles` proves that this answers what `LeanBoot.Spec.Handles` says.
-/

namespace LeanBoot.Core.Handles

variable {w : UInt64}

open Mem (word put)
open Rows

/-- Leaves in word 5 the place of the first row that is `good`, plus 1, or 0. -/
@[inline] def search (m : Mem w) (good : UInt64 → UInt64 → UInt64 → UInt64 → Bool) : Mem w :=
  loop (word m 2) 0 (put m 5 0) fun x m =>
    if h : x < slots w then
      if good (part m x 0 h) (part m x 1 h) (part m x 2 h) (part m x 3 h) then
        .stop (put m 5 (x + 1))
      else .again (x + 1) m
    else .stop m

/-- Searches for a protocol on a handle. -/
def seek (m : Mem w) (h a b : UInt64) : Mem w :=
  search m fun h' a' b' _ => h' == h && a' == a && b' == b

/-- Searches for an interface of a protocol on a handle. -/
def seekRow (m : Mem w) (h a b interface : UInt64) : Mem w :=
  search m fun h' a' b' interface' => h' == h && a' == a && b' == b && interface' == interface

/-- Says that a protocol is not on a handle: 2 if the handle is open, and otherwise 1. -/
def lacks (m : Mem w) (h : UInt64) : Mem w :=
  let m := search m fun h' _ _ _ => h' == h
  put m 0 (if word m 5 = 0 then 1 else 2)

/-- Writes a row after the last one. If there is no room, nothing changes. -/
@[inline] def add (m : Mem w) (h a b interface answer : UInt64) : Mem w :=
  let n := word m 2
  if c : n < slots w then put (put (put (write m n h a b interface c) 2 (n + 1)) 0 0) 1 answer
  else put m 0 4

/-- Moves the rows after place `i` down by one. -/
def shut (i : UInt64) (m : Mem w) : Mem w :=
  let n := word m 2
  loop (n - i - 1) i m fun x m =>
    if h : x < slots w ∧ x + 1 < slots w then
      .again (x + 1) (write m x (part m (x + 1) 0 h.2) (part m (x + 1) 1 h.2)
        (part m (x + 1) 2 h.2) (part m (x + 1) 3 h.2) h.1)
    else .stop m

/-! ## The calls -/

/-- An empty table. What the words held does not matter. -/
@[export lean_boot_handles_start]
def start (w : UInt64) (m : Mem w) : Mem w := put (put (put (put m 0 0) 1 0) 2 0) 3 1

/-- Puts a protocol on a new handle. -/
@[export lean_boot_handles_create]
def create (w a b interface : UInt64) (m : Mem w) : Mem w :=
  let next := word m 3
  if next = 18446744073709551615 then put m 0 4
  else
    let m := add m next a b interface next
    if word m 0 = 0 then put m 3 (next + 1) else m

/-- Puts a protocol on a handle. -/
@[export lean_boot_handles_install]
def install (w h a b interface : UInt64) (m : Mem w) : Mem w :=
  let m := seek m h a b
  if word m 5 = 0 then
    let m := lacks m h
    if word m 0 = 2 then add m h a b interface 0 else m
  else put m 0 3

/-- Takes a protocol off a handle. -/
@[export lean_boot_handles_uninstall]
def uninstall (w h a b interface : UInt64) (m : Mem w) : Mem w :=
  let m := seekRow m h a b interface
  let x := word m 5
  if x = 0 then lacks m h
  else
    let m := shut (x - 1) m
    put (put m 2 (word m 2 - 1)) 0 0

/-- Puts a new interface in the place of a protocol's old one. -/
@[export lean_boot_handles_replace]
def replace (w h a b old new : UInt64) (m : Mem w) : Mem w :=
  let m := seekRow m h a b old
  let x := word m 5
  if c : x - 1 < slots w then put (write m (x - 1) h a b new c) 0 0 else lacks m h

/-- Finds a protocol on a handle. -/
@[export lean_boot_handles_find]
def find (w h a b : UInt64) (m : Mem w) : Mem w :=
  let m := seek m h a b
  let x := word m 5
  if c : x - 1 < slots w then
    let interface := part m (x - 1) 3 c
    put (put m 0 0) 1 interface
  else lacks m h

end LeanBoot.Core.Handles

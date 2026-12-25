-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Text

/-!
# Load options: the code that runs

| Word | Holds |
|---|---|
| 0 | 0 if the option can be started, 1 if it is damaged, 2 if it is off |
| 1, 2 | where its first path starts, and how long it is |
| 3, 4 | where the bytes for the program start, and how many there are |
| 5 | where the list of paths starts, or 0 if the description does not end |
| 6 | how long the first path is, or 0 if it does not end |
-/

namespace LeanBoot.Core.LoadOption

variable {n w : UInt64}

open Mem (word put)

/-- Looks for the 0 after the description. -/
def describe (t : @& Input n) (m : Mem w) : Mem w :=
  loop (if n < 6 then 0 else (n - 6) / 2) 0 (put m 5 0) fun k m =>
    if t.half (6 + 2 * k) = 0 then .stop (put m 5 (8 + 2 * k)) else .again (k + 1) m

/-- Follows the nodes of the first path in `length` bytes at `start`. -/
def follow (t : @& Input n) (start length : UInt64) (m : Mem w) : Mem w :=
  loop (length / 4 + 1) 0 (put m 6 0) fun p m =>
    let size := t.half (start + p + 2)
    if length < p + 4 ∨ size < 4 ∨ length < p + size then .stop m
    else if t.half (start + p) = 0xff7f then .stop (put m 6 (if size = 4 then p + 4 else 0))
    else .again (p + size) m

/-- Whether it is active, and one to boot. -/
def boots (t : @& Input n) : Bool := t.word 0 % 2 = 1 && t.word 0 / 256 % 32 = 0

/-- Reads an option. -/
def read (t : @& Input n) (m : Mem w) : Mem w :=
  let m := describe t m
  let start := word m 5
  if start = 0 then put m 0 1
  else
    let length := t.half 4
    if n - start < length then put m 0 1
    else
      let m := follow t start length m
      let path := word m 6
      if path = 0 then put m 0 1
      else if boots t then
        put (put (put (put (put m 0 0) 1 start) 2 path) 3 (start + length)) 4 (n - start - length)
      else put m 0 2

/-- Reads an option, as it is linked. -/
@[export lean_boot_option_read]
def readCall (n w : UInt64) (t : Input n) (m : Mem w) : Mem w := Mem.after t (read t m)

end LeanBoot.Core.LoadOption

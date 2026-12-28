-- SPDX-License-Identifier: MIT
import LeanBoot.Text.Impl

/-!
# Variables: the code that runs

The store and what a call has to remember are in the caller's words:

| Word | Holds |
|---|---|
| 0 | the status: 0 done, 1 missing, 2 other attributes, 3 full, 4 not since boot services have ended |
| 1 | the place of the variable that was found, counted from word 32 on |
| 2 | how many words the variables take |
| 3 | 1 once boot services have ended, else 0 |
| 4 | 1 if the last search found something, else 0 |
| 5 | whether the last name that was compared is the same |
| 32 on | the variables, one after the other |

A variable is five words, which are the two of its GUID, how many bytes its name has, how many its
data has, and its attributes. Then come the bytes of the name and those of the data, eight in a word,
the first one lowest, each with zeros up to a whole word.

`LeanBoot.Variables.Refinement` proves that this answers what `LeanBoot.Variables.Spec` says.
-/

namespace LeanBoot.Core.Variables

variable {n d w : UInt64}

open Mem (word put)

/-! ## Words and bytes -/

/-- Loads word `i` of the variables, or 0 if there is none. -/
@[inline] def load (m : @& Mem w) (i : UInt64) : UInt64 :=
  if h : i < w - 32 then
    m.get (32 + i) (by
      have := m.room; have := w.toNat_lt
      simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod] at h ⊢
      omega)
  else 0

/-- Stores to word `i` of the variables, if there is one. -/
@[inline] def store (m : Mem w) (i v : UInt64) : Mem w :=
  if h : i < w - 32 then
    m.set (32 + i) v (by
      have := m.room; have := w.toNat_lt
      simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod] at h ⊢
      omega)
  else m

/-- How many words some bytes take. There must be fewer than 2^64 - 7. -/
@[inline] def wordsOf (bytes : UInt64) : UInt64 := (bytes + 7) / 8

/-- Eight bytes as a word. -/
@[inline] def gather (byte : UInt64 → UInt64) (i : UInt64) : UInt64 :=
  byte i + byte (i + 1) * 256 + byte (i + 2) * 65536 + byte (i + 3) * 16777216 +
    byte (i + 4) * 4294967296 + byte (i + 5) * 1099511627776 + byte (i + 6) * 281474976710656 +
    byte (i + 7) * 72057594037927936

/-- Eight bytes of an input. Those outside count as 0. -/
def eight (t : @& Input n) (i : UInt64) : UInt64 := gather (fun i => t.at i) i

/-- Byte `i` of `old` ones that start in word `from_`, and after them those of an input. -/
def joined (t : @& Input d) (m : @& Mem w) (from_ old i : UInt64) : UInt64 :=
  if i < old then load m (from_ + i / 8) >>> (i % 8 * 8) % 256 else t.at (i - old)

/-- How many words the variable at `p` takes. -/
@[inline] def sizeAt (m : @& Mem w) (p : UInt64) : UInt64 :=
  5 + wordsOf (load m (p + 2)) + wordsOf (load m (p + 3))

/-- Whether the variable at `p` can be seen now. -/
@[inline] def shows (m : @& Mem w) (p : UInt64) : Bool :=
  word m 3 == 0 || load m (p + 4) / 4 % 2 == 1

/-! ## Loops -/

/-- Compares a name with that of the variable at `p`, into word 5. -/
def compare (t : @& Input n) (a b p : UInt64) (m : Mem w) : Mem w :=
  if load m p == a && load m (p + 1) == b && load m (p + 2) == n && shows m p then
    loop (wordsOf n) 0 (put m 5 1) fun j m =>
      if eight t (8 * j) = load m (p + 5 + j) then .again (j + 1) m else .stop (put m 5 0)
  else put m 5 0

/-- Searches for a variable that can be seen. -/
def seek (t : @& Input n) (a b : UInt64) (m : Mem w) : Mem w :=
  loop (word m 2) 0 (put m 4 0) fun p m =>
    if p < word m 2 then
      let m := compare t a b p m
      if word m 5 = 1 then .stop (put (put m 4 1) 1 p)
      else
        let next := p + sizeAt m p
        .again next m
    else .stop m

/-- Searches for the first variable from `p` on that can be seen. -/
def skip (p : UInt64) (m : Mem w) : Mem w :=
  loop (word m 2) p (put m 4 0) fun p m =>
    if p < word m 2 then
      if shows m p then .stop (put (put m 4 1) 1 p)
      else
        let next := p + sizeAt m p
        .again next m
    else .stop m

/-- Takes the variable at `p` away: moves the words after it down. -/
def shut (p : UInt64) (m : Mem w) : Mem w :=
  let size := sizeAt m p
  let left := word m 2 - size
  let m := loop (left - p) p m fun x m =>
    let v := load m (x + size)
    .again (x + 1) (store m x v)
  put m 2 left

/-- Writes the words of a name. -/
def putName (t : @& Input n) (to : UInt64) (m : Mem w) : Mem w :=
  loop (wordsOf n) 0 m fun j m => .again (j + 1) (store m (to + j) (eight t (8 * j)))

/-- Writes the words of `whole` bytes, of which `old` are there already. -/
def putData (t : @& Input d) (from_ old whole to : UInt64) (m : Mem w) : Mem w :=
  loop (wordsOf whole) 0 m fun j m =>
    let v := gather (fun i => joined t m from_ old i) (8 * j)
    .again (j + 1) (store m (to + j) v)

/-- Writes a variable after the last one. -/
def add (t : @& Input n) (u : @& Input d) (a b attributes from_ old : UInt64) (m : Mem w) : Mem w :=
  let p := word m 2
  let m := store (store (store (store (store m p a) (p + 1) b) (p + 2) n) (p + 3) (old + d)) (p + 4)
    attributes
  let m := putName t (p + 5) m
  let m := putData u from_ old (old + d) (p + 5 + wordsOf n) m
  put m 2 (p + 5 + wordsOf n + wordsOf (old + d))

/-! ## The calls -/

/-- An empty store. What the words held does not matter. -/
@[export lean_boot_variables_start]
def start (w : UInt64) (m : Mem w) : Mem w := put (put (put m 0 0) 2 0) 3 0

/-- The most words of one variable. -/
@[inline] def share (w : UInt64) : UInt64 := (w - 32) / 3

/-- Writes a variable in the place of the one at `p`, if `found` is 1. -/
def change (t : @& Input n) (u : @& Input d) (a b attributes more found p : UInt64) (m : Mem w) :
    Mem w :=
  let was := if found = 1 then sizeAt m p else 0
  let old := if found = 1 ∧ more = 1 then load m (p + 3) else 0
  let from_ := p + 5 + wordsOf n
  if w < n / 8 ∨ w < d / 8 then put m 0 3
  else
    let size := 5 + wordsOf n + wordsOf (old + d)
    if share w < size ∨ w - 32 - share w < word m 2 - was + size then put m 0 3
    else
      let m := add t u a b attributes from_ old m
      put (if found = 1 then shut p m else m) 0 0

/-- `SetVariable` while word 3 is 0. `more` is 1 to add to what is there, and otherwise 0. -/
def place (t : @& Input n) (u : @& Input d) (a b attributes more : UInt64) (m : Mem w) : Mem w :=
  let m := seek t a b m
  let found := word m 4
  let p := word m 1
  if more = 0 ∧ (d = 0 ∨ attributes / 2 % 4 = 0) then
    if found = 1 then put (shut p m) 0 0 else put m 0 1
  else if d = 0 then put m 0 0
  else if found = 1 ∧ load m (p + 4) ≠ attributes then put m 0 2
  else change t u a b attributes more found p m

/-- `SetVariable`. Once boot services have ended, word 3 is 0 meanwhile, so that a variable is found that
nobody can see any more. Then only one with the attributes 7 changes. -/
def set (t : @& Input n) (u : @& Input d) (a b attributes more : UInt64) (m : Mem w) : Mem w :=
  let ended := word m 3
  if ended = 0 then place t u a b attributes more m
  else
    let m := put m 3 0
    let m := seek t a b m
    let found := word m 4
    let p := word m 1
    if (found = 1 ∧ load m (p + 4) ≠ 7) ∨ ¬ (more = 0 ∧ (d = 0 ∨ attributes / 2 % 4 = 0)) ∧ attributes ≠ 7 then
      let m := put m 3 ended
      put m 0 4
    else
      let m := place t u a b attributes more m
      put m 3 ended

/-- `SetVariable`, as it is linked. -/
@[export lean_boot_variables_set]
def setCall (n d w a b attributes more : UInt64) (t : Input n) (u : Input d) (m : Mem w) : Mem w :=
  Mem.after t (Mem.after u (set t u a b attributes more m))

/-- `GetVariable`: leaves the place of the variable. -/
def find (t : @& Input n) (a b : UInt64) (m : Mem w) : Mem w :=
  let m := seek t a b m
  put m 0 (if word m 4 = 1 then 0 else 1)

/-- `GetVariable`, as it is linked. -/
@[export lean_boot_variables_find]
def findCall (n w a b : UInt64) (t : Input n) (m : Mem w) : Mem w := Mem.after t (find t a b m)

/-- `GetNextVariableName`: leaves the place of the next variable. Word 0 is 1 if there is no variable
with this name, and word 4 is 0 if there is none after it. -/
def next (t : @& Input n) (a b : UInt64) (m : Mem w) : Mem w :=
  if n = 0 then put (skip 0 m) 0 0
  else
    let m := seek t a b m
    if word m 4 = 1 then
      let p := word m 1
      let p := p + sizeAt m p
      put (skip p m) 0 0
    else put m 0 1

/-- `GetNextVariableName`, as it is linked. -/
@[export lean_boot_variables_next]
def nextCall (n w a b : UInt64) (t : Input n) (m : Mem w) : Mem w := Mem.after t (next t a b m)

/-- Boot services end. -/
@[export lean_boot_variables_close]
def close (w : UInt64) (m : Mem w) : Mem w := put m 3 1

end LeanBoot.Core.Variables

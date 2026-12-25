-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Text

/-!
# Directories: the code that runs

The words of an answer:

| Word | What it holds |
|---|---|
| 0 | 0 if there is an entry, 1 at the end of the directory |
| 1 | its slot |
| 2 | its attributes |
| 3 | its first cluster |
| 4 | its size |
| 5, 6, 7 | when it was made, last written and last read |
| 8, 9 | how many units its long and its short name have |
| 10 | 1 if the name that was asked about is one of the two, else 0 |
| 11 to 14 | used while it works |
| 32 to 286 | the long name |
| 288 to 299 | the short name |
| 320 to 574 | the name to compare with, which the caller writes |

So the caller hands over 640 words or more.
-/

namespace LeanBoot.Core.Names

open Mem

variable {n w : UInt64}

/-! ## Loops -/

/-- Looks for the first of some numbers that has a property, and leaves it, or the one after them,
in a word. -/
@[inline] def seek (m : Mem w) (most x to : UInt64) (h : to.toNat < 32)
    (p : UInt64 → Mem w → Bool) : Mem w :=
  loop most x (put m to (x + most) h) fun x m =>
    if p x m then .stop (put m to x h) else .again (x + 1) m

/-- Loads any word. -/
@[inline] def far (m : @& Mem w) (i : UInt64) : UInt64 :=
  if h : i < w then m.get i (UInt64.lt_iff_toNat_lt.mp h) else 0

/-- Writes as many words as word `count` says, from `to` on. -/
@[inline] def fill (m : Mem w) (count : UInt64) (hc : count.toNat < 32) (to : UInt64)
    (f : UInt64 → Mem w → UInt64) : Mem w :=
  loop (word m count hc) 0 m fun i m =>
    let v := f i m
    if h : to + i < w then .again (i + 1) (m.set (to + i) v (UInt64.lt_iff_toNat_lt.mp h))
    else .again (i + 1) m

/-! ## Entries. `s` is where a slot starts. -/

/-- What the slot is. -/
@[inline] def attributes (t : @& Input n) (s : UInt64) : UInt64 := t.at (s + 11)

/-- Whether it is an entry that was asked for. -/
def wanted (t : @& Input n) (label s : UInt64) : Bool :=
  t.at s ≠ 0xe5 && attributes t s % 64 ≠ 15 &&
    (if attributes t s / 8 % 2 = 1 then label ≠ 0 else label = 0)

/-! ## Long names -/

/-- Adds one byte to a checksum. -/
@[inline] def turn (s x : UInt64) : UInt64 := (s % 2 * 128 + s / 2 + x) % 256

/-- The checksum of a short name. -/
def checksum (t : @& Input n) (s : UInt64) : UInt64 :=
  turn (turn (turn (turn (turn (turn (turn (turn (turn (turn (turn 0 (t.at s)) (t.at (s + 1)))
    (t.at (s + 2))) (t.at (s + 3))) (t.at (s + 4))) (t.at (s + 5))) (t.at (s + 6)))
    (t.at (s + 7))) (t.at (s + 8))) (t.at (s + 9))) (t.at (s + 10))

/-- Whether the slot `j + 1` before slot `k` is part `j` of its long name. -/
def isPart (t : @& Input n) (k sum j : UInt64) : Bool :=
  if j < k then
    let s := 32 * (k - 1 - j)
    attributes t s % 64 = 15 && t.at (s + 13) = sum && (t.at s = j + 1 || t.at s = j + 65)
  else false

/-- Whether it is marked as the last. -/
def isLast (t : @& Input n) (k j : UInt64) : Bool := t.at (32 * (k - 1 - j)) = j + 65

/-- Where unit `o` of a part is in its slot. -/
@[inline] def unitPlace (o : UInt64) : UInt64 :=
  if o < 5 then 1 + 2 * o else if o < 11 then 4 + 2 * o else 6 + 2 * o

/-- Unit `i` of the long name. -/
def unit (t : @& Input n) (k i : UInt64) : UInt64 :=
  t.half (32 * (k - 1 - i / 13) + unitPlace (i % 13))

/-- Reads the long name of slot `k`. -/
def readLong (t : @& Input n) (k : UInt64) (m : Mem w) : Mem w :=
  let sum := checksum t (32 * k)
  let m := seek m 20 0 11 (by decide) fun j _ => !isPart t k sum j || isLast t k j
  let last := word m 11
  let parts := if last < 20 && isPart t k sum last then last + 1 else 0
  let m := seek m (13 * parts) 0 11 (by decide) fun i _ => unit t k i = 0
  let length := word m 11
  fill (put m 8 (if length ≤ 255 then length else 0)) 8 (by decide) 32 fun i _ => unit t k i

/-! ## Short names -/

/-- Finds how many of some bytes are left without the spaces at the end. -/
def trim (t : @& Input n) (place count : UInt64) (m : Mem w) (to : UInt64)
    (h : to.toNat < 32 := by decide) : Mem w :=
  let m := seek m count 0 to h fun j _ => t.at (place + (count - 1 - j)) ≠ 32
  let spaces := word m to h
  put m to (count - spaces) h

/-- The small letter for a capital of ASCII. -/
@[inline] def lower (x : UInt64) : UInt64 := if 65 ≤ x ∧ x ≤ 90 then x + 32 else x

/-- Unit `i` of the short name, whose first part has `base` units. -/
def shortUnit (t : @& Input n) (s base i : UInt64) : UInt64 :=
  let case := t.at (s + 12)
  if i < base then
    let x := t.at (s + i)
    if i = 0 ∧ x = 5 then 0xe5 else if case / 8 % 2 = 1 then lower x else x
  else if i = base then 46
  else
    let x := t.at (s + 7 + (i - base))
    if case / 16 % 2 = 1 then lower x else x

/-- Reads the short name of the slot at `s`. -/
def readShort (t : @& Input n) (label s : UInt64) (m : Mem w) : Mem w :=
  let m := trim t s (if label = 0 then 8 else 11) m 12
  let m := trim t (s + 8) (if label = 0 then 3 else 0) m 13
  let base := word m 12
  let rest := word m 13
  fill (put m 9 (base + if rest = 0 then 0 else 1 + rest)) 9 (by decide) 288
    fun i _ => shortUnit t s base i

/-! ## Answers -/

/-- Reads slot `k`. -/
def entry (t : @& Input n) (wide label k : UInt64) (m : Mem w) : Mem w :=
  let s := 32 * k
  let m := put (put (put m 0 0) 1 k) 2 (attributes t s)
  let m := put m 3 (t.half (s + 26) + if wide = 0 then 0 else t.half (s + 20) * 65536)
  let m := put (put m 4 (t.word (s + 28))) 5 (t.word (s + 14))
  let m := put (put m 6 (t.word (s + 22))) 7 (t.half (s + 18))
  readShort t label s (readLong t k m)

/-- Finds the next entry from slot `k` on, and reads it. -/
def next (t : @& Input n) (wide label k : UInt64) (m : Mem w) : Mem w :=
  let slots := n / 32
  let m := seek m (if k < slots then slots - k else 0) k 11 (by decide)
    fun k _ => t.at (32 * k) = 0 || wanted t label (32 * k)
  let k := word m 11
  if k < slots ∧ t.at (32 * k) ≠ 0 then entry t wide label k m else put m 0 1

/-- The small letter for a capital. -/
@[inline] def fold (x : UInt64) : UInt64 :=
  if (65 ≤ x && x ≤ 90) || (192 ≤ x && x ≤ 222 && x ≠ 215) then x + 32 else x

/-- Whether the name to compare with is the one from word `at_` on, if both have `count` units:
word 11 is `count` afterwards. -/
def compare (m : Mem w) (count at_ : UInt64) : Mem w :=
  seek m count 0 11 (by decide) fun i m => fold (far m (320 + i)) ≠ fold (far m (at_ + i))

/-- Whether the name to compare with is one of the entry's two. -/
def same (count : UInt64) (m : Mem w) : Mem w :=
  let m := put m 10 0
  if count = 0 ∨ 255 < count then m
  else
    let m := if count = word m 8 then compare m count 32 else put m 11 256
    if word m 11 = count then put m 10 1
    else
      let m := if count = word m 9 then compare m count 288 else put m 11 256
      if word m 11 = count then put m 10 1 else m

/-! ## As the caller calls them -/

/-- Finds the next entry of a directory from slot `from_` on, or the volume's label. -/
@[export lean_boot_names_next]
def nextCall (n w wide label from_ : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (next t wide label from_ m)

/-- Compares a name of so many units with the two of the entry that was found last. -/
@[export lean_boot_names_same]
def sameCall (w count : UInt64) (m : Mem w) : Mem w := same count m

end LeanBoot.Core.Names

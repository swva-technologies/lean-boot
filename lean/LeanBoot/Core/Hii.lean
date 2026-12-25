-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Text

/-!
# Lists of packages: the code that runs

| Word | Holds |
|---|---|
| 0 | 1 if there is an answer, else 0 |
| 1 to 10 | the numbers of the answer |
| 11 to 19 | the block that was read last: its kind, its font, where it leads, how many numbers it has, where the next one starts, how many texts it has, where they start and must have ended, and how wide their units are |
| 20, 21 | how many texts are left to pass, and where the last one ended, or 0 |
| 22, 23 | the first number of a block, and the highest number of a font so far |
| 24, 25 | how a walk through blocks ended, and where |
| 26 | the number that is looked for |
| 27 | 1 if what was checked is good |
| 28, 29 | where the languages of a package end, and where the first one does |
| 30 | where a layout or a package starts |

No place is above 2^34, so no sum here wraps.
-/

namespace LeanBoot.Core.Hii

variable {n w : UInt64}

open Mem (word put)

/-! ## Texts and blocks -/

/-- A unit of a text. -/
@[inline] def unit (t : @& Input n) (wide x : UInt64) : UInt64 := if wide = 1 then t.at x else t.half x

/-- Passes `count` texts from `place` on. -/
def after (t : @& Input n) (stop wide also count place : UInt64) (m : Mem w) : Mem w :=
  loop ((if stop < place then 0 else stop - place) + 2) place (put (put m 20 count) 21 0) fun x m =>
    let left := word m 20
    if left = 0 then .stop (put m 21 x)
    else if stop < x + wide then .stop m
    else
      let u := unit t wide x
      if u = 0 ∨ u = also then .again (x + wide) (put m 20 (left - 1)) else .again (x + wide) m

/-- Leaves a block. -/
@[inline] def leave (m : Mem w) (kind font from_ count next many start limit wide : UInt64) : Mem w :=
  put (put (put (put (put (put (put (put (put m 11 kind) 12 font) 13 from_) 14 count) 15 next) 16 many)
    17 start) 18 limit) 19 wide

/-- Leaves a block with one more length. -/
def extended (t : @& Input n) (stop place head length : UInt64) (m : Mem w) : Mem w :=
  if length < head ∨ stop < place + length then put m 11 0
  else if t.at (place + 1) = 0x40 then
    leave m 5 (t.at (place + head)) (place + head + 1) 0 (place + length) 1 (place + head + 7)
      (place + length) 2
  else leave m 6 0 0 0 (place + length) 0 (place + length) 0 1

/-- Leaves a block of texts. -/
def textual (stop wide font count start : UInt64) (m : Mem w) : Mem w :=
  leave m 2 font start count 0 count start stop wide

/-- Reads the head of a block. -/
def head (t : @& Input n) (stop place : UInt64) (m : Mem w) : Mem w :=
  let sort := t.at place
  if stop ≤ place then put m 11 0
  else if sort = 0 then put m 11 1
  else if 0x10 ≤ sort ∧ sort < 0x18 then
    let wide := if sort < 0x14 then 1 else 2
    if sort % 4 = 0 then textual stop wide 0 1 (place + 1) m
    else if sort % 4 = 1 then textual stop wide (t.at (place + 1)) 1 (place + 2) m
    else if sort % 4 = 2 then textual stop wide 0 (t.half (place + 1)) (place + 3) m
    else textual stop wide (t.at (place + 1)) (t.half (place + 2)) (place + 4) m
  else if sort = 0x20 then leave m 3 0 (t.half (place + 1)) 1 (place + 3) 0 (place + 3) 0 1
  else if sort = 0x21 then leave m 4 0 0 (t.half (place + 1)) (place + 3) 0 (place + 3) 0 1
  else if sort = 0x22 then leave m 4 0 0 (t.at (place + 1)) (place + 2) 0 (place + 2) 0 1
  else if sort = 0x30 then extended t stop place 3 (t.at (place + 2)) m
  else if sort = 0x31 then extended t stop place 4 (t.half (place + 2)) m
  else if sort = 0x32 then extended t stop place 6 (t.word (place + 2)) m
  else put m 11 0

/-- Ends a block whose texts were passed. -/
def close (stop : UInt64) (m : Mem w) : Mem w :=
  let e := word m 21
  if e = 0 then put m 11 0
  else
    let next := if word m 11 = 2 then e else word m 15
    if stop < next then put m 11 0 else put m 15 next

/-- Reads a block. -/
def block (t : @& Input n) (stop place : UInt64) (m : Mem w) : Mem w :=
  let m := head t stop place m
  if word m 11 < 2 then m
  else
    let limit := word m 18
    let wide := word m 19
    let many := word m 16
    let start := word m 17
    close stop (after t limit wide 0 many start m)

/-- Goes from block to block until one has a number, or is a font if `fonts` is 1. -/
def go (t : @& Input n) (stop number fonts place : UInt64) (m : Mem w) : Mem w :=
  loop ((if stop < place then 0 else stop - place) + 1) place (put (put (put m 22 1) 23 0) 24 0)
    fun x m =>
      let m := block t stop x m
      let kind := word m 11
      if kind = 0 then .stop m
      else if kind = 1 then .stop (put (put m 24 1) 25 x)
      else
        let first := word m 22
        let next := first + word m 14
        if 0x10000 < next then .stop m
        else if fonts = 1 ∧ kind = 5 ∨ first ≤ number ∧ number < next then
          .stop (put (put m 24 2) 25 x)
        else
          let on := word m 15
          let font := word m 12
          let top := word m 23
          .again on (put (put m 22 next) 23 (if kind = 5 ∧ top < font then font else top))

/-! ## Packages of strings -/

/-- Reads all of a package of strings, and leaves in word 27 whether it could. -/
def strings (t : @& Input n) (p stop : UInt64) (m : Mem w) : Mem w :=
  let blocks := p + t.word (p + 8)
  let m := put m 27 0
  if stop < blocks then m
  else
    let m := after t blocks 1 0 1 (p + 46) m
    let languages := word m 21
    if languages = 0 then m
    else
      let m := after t blocks 1 0x3b 1 (p + 46) (put m 28 (languages - 1))
      let language := word m 21
      if language = 0 then m
      else
        let m := go t stop 0 0 blocks (put m 29 (language - 1))
        if word m 24 = 1 then put m 27 1 else m

/-- Leaves the first part of an answer about a number: its block. -/
def told (start end_ : UInt64) (m : Mem w) : Mem w :=
  let place := word m 25
  let first := word m 22
  let kind := word m 11
  let font := word m 12
  let from_ := word m 13
  let count := word m 14
  let next := word m 15
  let wide := word m 19
  put (put (put (put (put (put (put (put (put (put (put m 0 1) 1 place) 2 first) 3 kind) 4 font) 5 from_)
    6 count) 7 next) 8 wide) 9 start) 10 end_

/-- Finds the block that has a number. -/
def named (t : @& Input n) (number : UInt64) (m : Mem w) : Mem w :=
  let m := go t n number 0 (t.word 8) (put m 0 0)
  if word m 24 = 2 then
    if word m 11 = 2 then
      let wide := word m 19
      let first := word m 22
      let from_ := word m 17
      let m := after t n wide 0 (number - first) from_ m
      let start := word m 21
      if start = 0 then m
      else
        let m := after t n wide 0 1 start m
        let end_ := word m 21
        if end_ = 0 then m else told start end_ m
    else told 0 0 m
  else m

/-- Finds the string of a number. -/
def string (t : @& Input n) (number : UInt64) (m : Mem w) : Mem w :=
  loop 0x10000 number (put m 27 0) fun x m =>
    let m := named t x m
    if word m 0 = 0 then .stop m
    else if word m 3 = 2 then .stop (put m 27 1)
    else if word m 3 = 3 then .again (word m 5) m
    else .stop m

/-- Finds the next font. -/
def font (t : @& Input n) (place : UInt64) (m : Mem w) : Mem w :=
  let m := go t n 0 1 (if place = 0 then t.word 8 else place) (put m 0 0)
  if word m 24 = 2 then
    let limit := word m 18
    let start := word m 17
    let m := after t limit 2 0 1 start m
    let e := word m 21
    if e = 0 then m
    else
      let number := word m 12
      let from_ := word m 13
      let next := word m 15
      put (put (put (put (put m 0 1) 1 number) 2 from_) 3 e) 4 next
  else m

/-! ## Keyboard layouts -/

/-- Whether there is a layout at a place. -/
@[inline] def layout (t : @& Input n) (stop place : UInt64) : Bool :=
  !(stop < place + 2 || t.half place < 23 || stop < place + t.half place)

/-- Reads all of a package of layouts, and leaves in word 27 whether it could. -/
def keyboard (t : @& Input n) (p stop : UInt64) (m : Mem w) : Mem w :=
  let m := put m 27 0
  if stop < p + 6 then m
  else
    loop (t.half (p + 4) + 1) (t.half (p + 4)) (put m 30 (p + 6)) fun left m =>
      if left = 0 then .stop (put m 27 1)
      else
        let place := word m 30
        if layout t stop place then .again (left - 1) (put m 30 (place + t.half place)) else .stop m

/-! ## Lists -/

/-- The length of the package at a place. -/
@[inline] def length (t : @& Input n) (place : UInt64) : UInt64 := t.half place + t.at (place + 2) * 65536

/-- Whether there is a package at a place. -/
@[inline] def package (t : @& Input n) (place : UInt64) : Bool :=
  !(n < place + 4 || length t place < 4 || n < place + length t place ||
    t.at (place + 3) = 1 && length t place < 20)

/-- Whether what a package holds can be read, in word 27. -/
def readable (t : @& Input n) (kind p stop : UInt64) (m : Mem w) : Mem w :=
  if kind = 0 then put m 27 0
  else if kind = 4 then strings t p stop m
  else if kind = 9 then keyboard t p stop m
  else put m 27 1

/-- Whether a list is good, in word 0. -/
def good (t : @& Input n) (m : Mem w) : Mem w :=
  let m := put m 0 0
  if t.word 16 = n then
    loop (n / 4 + 1) 20 m fun x m =>
      if package t x then
        let next := x + length t x
        if t.at (x + 3) = 0xdf then .stop (put m 0 (if next = n then 1 else 0))
        else
          let m := readable t (t.at (x + 3)) x next m
          if word m 27 = 1 then .again next m else .stop m
      else .stop m
  else m

/-- Whether the package at a place has a type. -/
@[inline] def has (t : @& Input n) (kind low high place : UInt64) : Bool :=
  t.at (place + 3) = kind && (kind ≠ 1 ||
    t.word (place + 4) + t.word (place + 8) * 0x100000000 = low &&
      t.word (place + 12) + t.word (place + 16) * 0x100000000 = high)

/-- Finds the next package of a type. -/
def typed (t : @& Input n) (kind low high place : UInt64) (m : Mem w) : Mem w :=
  loop (n / 4 + 1) place (put m 0 0) fun x m =>
    if package t x then
      if t.at (x + 3) = 0xdf then .stop m
      else if has t kind low high x then .stop (put (put m 0 1) 1 x)
      else .again (x + length t x) m
    else .stop m

/-! ## As the caller calls them -/

/-- Whether so many bytes are read at all, and the place is among them. -/
@[inline] def fits (n place : UInt64) : Bool := n < 0x100000000 && place ≤ n

/-- Checks a list. -/
@[export lean_boot_hii_good]
def goodCall (n w : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (if fits n 0 then good t m else put m 0 0)

/-- Reads the header of a package. -/
@[export lean_boot_hii_package]
def packageCall (n w place : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (if fits n place && package t place then
    put (put (put m 0 1) 1 (t.at (place + 3))) 2 (place + length t place) else put m 0 0)

/-- Finds the next package of a type. -/
@[export lean_boot_hii_typed]
def typedCall (n w kind low high place : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (if fits n place then typed t kind low high place m else put m 0 0)

/-- Reads all of a package of strings. -/
@[export lean_boot_hii_strings]
def stringsCall (n w : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (if fits n 0 then
    let m := strings t 0 n m
    let good := word m 27
    let languages := word m 28
    let language := word m 29
    let first := word m 22
    let place := word m 25
    let top := word m 23
    put (put (put (put (put (put m 0 good) 1 languages) 2 language) 3 first) 4 place) 5 top
  else put m 0 0)

/-- Finds the block of a number. -/
@[export lean_boot_hii_named]
def namedCall (n w number : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (if fits n 0 then named t number m else put m 0 0)

/-- Finds the string of a number. -/
@[export lean_boot_hii_string]
def stringCall (n w number : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (if fits n 0 then
    let m := string t number m
    let good := word m 27
    let wide := word m 8
    let font := word m 4
    let start := word m 9
    let end_ := word m 10
    put (put (put (put (put m 0 good) 1 wide) 2 font) 3 start) 4 end_
  else put m 0 0)

/-- Finds the next font. -/
@[export lean_boot_hii_font]
def fontCall (n w place : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (if fits n place then font t place m else put m 0 0)

/-- Finds the end of the name of a font. -/
@[export lean_boot_hii_face]
def faceCall (n w : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (if fits n 0 then
    let m := after t n 2 0 1 26 m
    let e := word m 21
    put (put m 0 (if e = 0 then 0 else 1)) 1 e
  else put m 0 0)

/-- Reads the header of a keyboard layout. -/
@[export lean_boot_hii_layout]
def layoutCall (n w i place : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (if fits n place && i < t.half 4 && layout t n place then
    put (put m 0 1) 1 (place + t.half place) else put m 0 0)

end LeanBoot.Core.Hii

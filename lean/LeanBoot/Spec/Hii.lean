-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# Lists of packages: what the core must answer

A program gives the HII database a list of packages (UEFI 2.11, section 33.3). The list has a GUID,
its own length as 32 bits, and then packages one after the other. Each has its length as 24 bits and
its kind as one byte, and one of the kind `df` is the last.

Two kinds are read further. A package of **strings** (section 33.3.6) names its languages and then has
blocks. The strings are numbered from 1 on, and a block says what its next few numbers stand for. A
package of **keyboard layouts** (section 33.3.9) has a count, and then layouts that each have a length
and a GUID.

Places count from the start of the bytes that are read. `stop` is where what is read ends, and `p`
is where a package starts, since a package is read inside its list and by itself. Fewer than 2^32
bytes are read.
-/

namespace LeanBoot.Spec.Hii

/-! ## Texts -/

/-- The place after `count` texts from `place` on. A unit has `wide` bytes, and a text ends with a
unit that is 0, or `also`. Each turn reads a unit. -/
def texts (b : Bytes) (stop wide also : Nat) : (turns count place : Nat) → Option Nat
  | 0, _, _ => none
  | turns + 1, count, place =>
    if count = 0 then some place
    else if stop < place + wide then none
    else if b.little place wide = 0 ∨ b.little place wide = also then
      texts b stop wide also turns (count - 1) (place + wide)
    else texts b stop wide also turns count (place + wide)

/-- The same with turns enough for any texts before `stop`. -/
def after (b : Bytes) (stop wide also count place : Nat) : Option Nat :=
  texts b stop wide also (stop - place + 2) count place

/-! ## Blocks of strings -/

/-- What a block is. `kind` says how to read the rest:

| Kind | Is |
|---|---|
| 0 | wrong |
| 1 | the end of the blocks |
| 2 | texts, one after the other |
| 3 | one string that is the same as that of the number `from_` |
| 4 | numbers that are left out |
| 5 | a font. Its size and its style are at `from_`, 6 bytes, and then its name |
| 6 | something else, without a string |
-/
structure Block where
  /-- What it is. -/
  kind : Nat
  /-- The number of the font, or 0. -/
  font : Nat := 0
  /-- Where its texts start, or as the table says. -/
  from_ : Nat := 0
  /-- How many numbers it has. -/
  count : Nat := 0
  /-- Where the next block starts. -/
  next : Nat := 0
  /-- How many texts it has, a font's name included. -/
  many : Nat := 0
  /-- Where they start. -/
  start : Nat := 0
  /-- Where they must have ended. -/
  limit : Nat := 0
  /-- How many bytes a unit of them has. -/
  wide : Nat := 1
  deriving DecidableEq, Repr

/-- A block that makes no sense. -/
def wrong : Block := { kind := 0 }

/-- A block with one more length. `head` is how many bytes come before its contents. -/
def extended (b : Bytes) (stop place head length : Nat) : Block :=
  if length < head ∨ stop < place + length then wrong
  else if b.little (place + 1) 1 = 0x40 then
    { kind := 5, font := b.little (place + head) 1, from_ := place + head + 1, next := place + length,
      many := 1, start := place + head + 7, limit := place + length, wide := 2 }
  else { kind := 6, next := place + length, start := place + length }

/-- A block of `count` texts. -/
def textual (stop wide font count start : Nat) : Block :=
  { kind := 2, font, from_ := start, count, many := count, start, limit := stop, wide }

/-- The head of the block at `place`. Where its texts end is not known yet. -/
def head (b : Bytes) (stop place : Nat) : Block :=
  let sort := b.little place 1
  let byte := b.little (place + 1) 1
  let half := b.little (place + 1) 2
  if stop ≤ place then wrong
  else if sort = 0 then { kind := 1 }
  else if 0x10 ≤ sort ∧ sort < 0x18 then
    let wide := if sort < 0x14 then 1 else 2
    -- The lowest bit has a font follow, and the one above it a count.
    if sort % 4 = 0 then textual stop wide 0 1 (place + 1)
    else if sort % 4 = 1 then textual stop wide byte 1 (place + 2)
    else if sort % 4 = 2 then textual stop wide 0 half (place + 3)
    else textual stop wide byte (b.little (place + 2) 2) (place + 4)
  else if sort = 0x20 then { kind := 3, from_ := half, count := 1, next := place + 3, start := place + 3 }
  else if sort = 0x21 then { kind := 4, count := half, next := place + 3, start := place + 3 }
  else if sort = 0x22 then { kind := 4, count := byte, next := place + 2, start := place + 2 }
  else if sort = 0x30 then extended b stop place 3 (b.little (place + 2) 1)
  else if sort = 0x31 then extended b stop place 4 (b.little (place + 2) 2)
  else if sort = 0x32 then extended b stop place 6 (b.little (place + 2) 4)
  else wrong

/-- The block at `place`. -/
def block (b : Bytes) (stop place : Nat) : Block :=
  let h := head b stop place
  if h.kind < 2 then h
  else match after b h.limit h.wide 0 h.many h.start with
    | none => wrong
    | some e =>
      let next := if h.kind = 2 then e else h.next
      if stop < next then wrong else { h with next }

/-- Where a walk through blocks ended. `kind` is 0 if a block was wrong, 1 at the end of the blocks,
and 2 at the block that was looked for. -/
structure Walk where
  /-- How it ended. -/
  kind : Nat
  /-- Where it stands. -/
  place : Nat := 0
  /-- The first number of the block there. -/
  first : Nat := 0
  /-- The highest number of a font before it. -/
  top : Nat := 0
  /-- The block that was found. -/
  found : Block := wrong
  deriving DecidableEq, Repr

/-- Goes from block to block until one has a number, or is a font if `fonts` is 1. Numbers have 16
bits. -/
def walk (b : Bytes) (stop number fonts : Nat) : (turns place first top : Nat) → Walk
  | 0, _, _, _ => { kind := 0 }
  | turns + 1, place, first, top =>
    let c := block b stop place
    if c.kind = 0 then { kind := 0 }
    else if c.kind = 1 then { kind := 1, place, first, top }
    else if 0x10000 < first + c.count then { kind := 0 }
    else if fonts = 1 ∧ c.kind = 5 ∨ first ≤ number ∧ number < first + c.count then
      { kind := 2, place, first, top, found := c }
    else walk b stop number fonts turns c.next (first + c.count)
      (if c.kind = 5 ∧ top < c.font then c.font else top)

/-- The same with turns enough for any blocks before `stop`. -/
def go (b : Bytes) (stop number fonts place : Nat) : Walk :=
  walk b stop number fonts (stop - place + 1) place 1 0

/-! ## Packages of strings -/

/-- What is known of a package of strings as a whole. -/
structure Strings where
  /-- Where its languages end. They start 46 bytes after it does. -/
  languages : Nat
  /-- Where the first of them ends, at a semicolon if there are more. -/
  language : Nat
  /-- The number after its highest one. -/
  numbers : Nat
  /-- Where its blocks end. -/
  place : Nat
  /-- The highest number of a font. -/
  font : Nat
  deriving DecidableEq, Repr

/-- Where the blocks of a package start. -/
def blocks (b : Bytes) (p : Nat) : Nat := p + b.little (p + 8) 4

/-- Reads all of a package of strings. -/
def strings (b : Bytes) (p stop : Nat) : Option Strings :=
  if stop < blocks b p then none
  else match after b (blocks b p) 1 0 1 (p + 46) with
    | none => none
    | some languages => match after b (blocks b p) 1 0x3b 1 (p + 46) with
      | none => none
      | some language =>
        let w := go b stop 0 0 (blocks b p)
        if w.kind = 1 then some ⟨languages - 1, language - 1, w.first, w.place, w.top⟩ else none

/-- What a number of a package stands for: where its block is, and its text if it has one. -/
structure Named where
  /-- Where the block starts. -/
  place : Nat
  /-- The first number of the block. -/
  first : Nat
  /-- The block. -/
  found : Block
  /-- Where the text starts, if the block has texts. -/
  start : Nat
  /-- Where the next text starts. -/
  end_ : Nat
  deriving DecidableEq, Repr

/-- The block that has a number, in the package that is all of the bytes. -/
def named (b : Bytes) (number : Nat) : Option Named :=
  let w := go b b.size number 0 (blocks b 0)
  if w.kind = 2 then
    if w.found.kind = 2 then
      match after b b.size w.found.wide 0 (number - w.first) w.found.start with
      | none => none
      | some start => match after b b.size w.found.wide 0 1 start with
        | none => none
        | some end_ => some ⟨w.place, w.first, w.found, start, end_⟩
    else some ⟨w.place, w.first, w.found, 0, 0⟩
  else none

/-- A string: how wide its units are, its font, and where it is, with its 0. -/
structure Text where
  /-- How many bytes a unit has. -/
  wide : Nat
  /-- The number of its font, or 0. -/
  font : Nat
  /-- Where it starts. -/
  start : Nat
  /-- Where it ends. -/
  end_ : Nat
  deriving DecidableEq, Repr

/-- The string of a number. A number can stand for the same string as another one, `turns` times at
most. -/
def follow (b : Bytes) : (turns number : Nat) → Option Text
  | 0, _ => none
  | turns + 1, number => match named b number with
    | none => none
    | some a =>
      if a.found.kind = 2 then some ⟨a.found.wide, a.found.font, a.start, a.end_⟩
      else if a.found.kind = 3 then follow b turns a.found.from_
      else none

/-- The string of a number. There are 65,536 numbers, so whoever takes more turns goes round in a
circle. -/
def string (b : Bytes) (number : Nat) : Option Text := follow b 0x10000 number

/-- The first font from the block at `place` on, or from the first block if that is 0: its number,
where its size is, where its name ends, and where the next block starts. -/
def font (b : Bytes) (place : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let w := go b b.size 0 1 (if place = 0 then blocks b 0 else place)
  if w.kind = 2 then
    match after b w.found.limit 2 0 1 w.found.start with
    | none => none
    | some e => some (w.found.font, w.found.from_, e, w.found.next)
  else none

/-- Where the name ends in a package that is one font. Its size is at 14, its style at 22 and its name
at 26. -/
def face (b : Bytes) : Option Nat := after b b.size 2 0 1 26

/-! ## Keyboard layouts -/

/-- Where the layout at a place ends. It has its length, a GUID and 5 bytes more. -/
def layout (b : Bytes) (stop place : Nat) : Option Nat :=
  if stop < place + 2 ∨ b.little place 2 < 23 ∨ stop < place + b.little place 2 then none
  else some (place + b.little place 2)

/-- Whether so many layouts follow one another from a place on. -/
def layouts (b : Bytes) (stop : Nat) : (count place : Nat) → Bool
  | 0, _ => true
  | count + 1, place => match layout b stop place with
    | none => false
    | some next => layouts b stop count next

/-- Whether a package of keyboard layouts can be read. -/
def keyboard (b : Bytes) (p stop : Nat) : Bool :=
  p + 6 ≤ stop ∧ layouts b stop (b.little (p + 4) 2) (p + 6) = true

/-- Where layout `i` of a package ends, if there is one with that number and it starts at `place`. -/
def nth (b : Bytes) (i place : Nat) : Option Nat :=
  if i < b.little 4 2 then layout b b.size place else none

/-! ## Lists -/

/-- A package: its kind, and where it ends. -/
structure Package where
  /-- Its kind. -/
  kind : Nat
  /-- Where the next one starts. -/
  next : Nat
  deriving DecidableEq, Repr

/-- The package at a place. One of the kind 1 has a GUID after its header. -/
def package (b : Bytes) (place : Nat) : Option Package :=
  let kind := b.little (place + 3) 1
  let length := b.little place 3
  if b.size < place + 4 ∨ length < 4 ∨ b.size < place + length ∨ kind = 1 ∧ length < 20 then none
  else some ⟨kind, place + length⟩

/-- Whether what a package holds can be read, if it is of a kind that is read here. The kind 0 stands
for all kinds, and no package is of it. -/
def readable (b : Bytes) (kind p stop : Nat) : Bool :=
  if kind = 0 then false
  else if kind = 4 then (strings b p stop).isSome
  else if kind = 9 then keyboard b p stop
  else true

/-- Whether packages follow one another from a place on, up to one that ends the list, and the list
does end there. -/
def tiled (b : Bytes) : (turns place : Nat) → Bool
  | 0, _ => false
  | turns + 1, place => match package b place with
    | none => false
    | some f =>
      if f.kind = 0xdf then f.next = b.size
      else if readable b f.kind place f.next then tiled b turns f.next
      else false

/-- Whether a list is good. It has the length that it states. -/
def good (b : Bytes) : Bool := b.little 16 4 = b.size ∧ tiled b (b.size / 4 + 1) 20 = true

/-- The first package from a place on that has a type. A GUID, as two numbers, is a part of the type
of the kind 1. -/
def seek (b : Bytes) (kind low high : Nat) : (turns place : Nat) → Option Nat
  | 0, _ => none
  | turns + 1, place => match package b place with
    | none => none
    | some f =>
      if f.kind = 0xdf then none
      else if f.kind = kind ∧ (kind = 1 → b.little (place + 4) 8 = low ∧ b.little (place + 12) 8 = high) then
        some place
      else seek b kind low high turns f.next

/-- The same with turns enough for any list. -/
def typed (b : Bytes) (kind low high place : Nat) : Option Nat :=
  seek b kind low high (b.size / 4 + 1) place

/-! ## Questions -/

/-- What the core can be asked about a list or about one package. -/
inductive Question where
  /-- Whether a list is good. -/
  | good
  /-- The package at a place of a list. -/
  | package (place : Nat)
  /-- The first package of a type from a place on. -/
  | typed (kind low high place : Nat)
  /-- What a package of strings holds. -/
  | strings
  /-- The block of a number. -/
  | named (number : Nat)
  /-- The string of a number. -/
  | string (number : Nat)
  /-- The next font of a package of strings. -/
  | font (place : Nat)
  /-- The name in a package that is one font. -/
  | face
  /-- A keyboard layout. -/
  | layout (i place : Nat)

/-- The place that a question names. -/
def Question.place : Question → Nat
  | .package place | .typed _ _ _ place | .font place | .layout _ place => place
  | _ => 0

/-- The numbers of an answer. `none` if there is none. -/
def answer (b : Bytes) : Question → Option (List Nat)
  | .good => if good b then some [] else none
  | .package place => (package b place).map fun f => [f.kind, f.next]
  | .typed kind low high place => (typed b kind low high place).map fun f => [f]
  | .strings => (strings b 0 b.size).map fun s => [s.languages, s.language, s.numbers, s.place, s.font]
  | .named number => (named b number).map fun a =>
    [a.place, a.first, a.found.kind, a.found.font, a.found.from_, a.found.count, a.found.next,
      a.found.wide, a.start, a.end_]
  | .string number => (string b number).map fun s => [s.wide, s.font, s.start, s.end_]
  | .font place => (font b place).map fun f => [f.1, f.2.1, f.2.2.1, f.2.2.2]
  | .face => (face b).map fun e => [e]
  | .layout i place => (nth b i place).map fun e => [e]

/-- The answer to a question. More bytes than any list can have get none. -/
def ask (q : Question) (b : Bytes) : Option (List Nat) :=
  if 2 ^ 32 ≤ b.size ∨ b.size < q.place then none else answer b q

end LeanBoot.Spec.Hii

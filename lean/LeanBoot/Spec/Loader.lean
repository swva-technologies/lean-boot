-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# Program loader: what the core must answer

A program is a PE32+ file for AArch64 (Microsoft's "PE Format", with what UEFI 2.11 says in
section 2.1). Two questions are asked of it.

* `opened`: what to copy where, how each page may be used, and where to start. The headers are
  the first part and every section is one more. Parts start on a page and come in the order of
  their addresses, so none shares a page with another.
* `walk`: the next 8-byte word to relocate, from a place in the table of relocations.

**What is refused.** A file for another machine or of another kind; a section that is both
writable and executable; a section that starts inside a page; and anything that lies outside the
file or outside the size the program states.
-/

namespace LeanBoot.Spec.Loader

/-- Why a file is refused. -/
inductive Refusal where
  /-- It is not a UEFI program for this machine. -/
  | foreign
  /-- It contradicts itself or the format. -/
  | malformed
  /-- One of its sections is both writable and executable. -/
  | writableCode
  /-- It has more sections than there is room for. -/
  | tooMany
  deriving DecidableEq, Repr

/-- How the pages of a part may be used. All of them can be read. -/
inductive Access where
  /-- Only read. -/
  | constants
  /-- Written. -/
  | data
  /-- Executed. -/
  | code
  deriving DecidableEq, Repr

/-- The headers or a section. -/
structure Part where
  /-- Its bytes in the file. What the file does not give is zero. -/
  source : Span
  /-- Its first page, counted from the start of the program. -/
  first : Nat
  /-- How many pages it has. -/
  pages : Nat
  /-- How they may be used. -/
  access : Access
  deriving DecidableEq, Repr

/-- The page after its last. -/
def Part.stop (p : Part) : Nat := p.first + p.pages

/-- A place in the table of relocations, which is divided in blocks. All places are offsets
in the file. -/
structure Cursor where
  /-- What is read next. -/
  at_ : Nat
  /-- Where the current block ends. -/
  stop : Nat
  /-- Where the table ends. -/
  last : Nat
  /-- The address the block's entries count from. -/
  page : Nat
  deriving DecidableEq, Repr

/-- A program that is not refused. -/
structure Program where
  /-- How many pages it takes. -/
  pages : Nat
  /-- Where to start it. -/
  entry : Nat
  /-- The address it was linked for. -/
  base : Nat
  /-- 10 for an application, 11 for a driver of the boot services. -/
  subsystem : Nat
  /-- It has to start at a multiple of so many pages. 0 is as good as 1. -/
  align : Nat
  /-- What to copy. -/
  parts : List Part
  /-- The start of its table of relocations. -/
  relocations : Cursor
  deriving DecidableEq, Repr

/-- How many parts the firmware keeps room for. -/
def rooms : Nat := 97

/-- The whole pages that so many bytes need. -/
def up (bytes : Nat) : Nat := (bytes + 4095) / 4096

/-- Section `i` of the table at `table`, if the parts before it end at page `at_`. The
program has `pages` pages. -/
def part (file : Bytes) (table pages i at_ : Nat) : Except Refusal Part :=
  let header := table + 40 * i
  let stated := file.little (header + 8) 4
  let address := file.little (header + 12) 4
  let held := file.little (header + 16) 4
  let place := file.little (header + 20) 4
  let flags := file.little (header + 36) 4
  -- A size of 0 in memory means the size in the file. Some old tools write that.
  let size := if stated = 0 then held else stated
  let length := min held size
  let written := flags / 2 ^ 31 % 2 = 1
  let executed := flags / 2 ^ 29 % 2 = 1
  if size = 0 then .ok ⟨⟨0, 0⟩, at_, 0, .constants⟩
  else if written ∧ executed then .error .writableCode
  else if address % 4096 = 0 ∧ at_ ≤ address / 4096 ∧ address / 4096 + up size ≤ pages ∧
      (length = 0 ∨ place + length ≤ file.size) then
    .ok ⟨if length = 0 then ⟨0, 0⟩ else ⟨place, length⟩, address / 4096, up size,
      if written then .data else if executed then .code else .constants⟩
  else .error .malformed

/-- The page after the last part. -/
def stop (parts : List Part) : Nat := (parts.getLast?.map Part.stop).getD 0

/-- The headers and the first `count` sections. -/
def parts (file : Bytes) (headers table pages : Nat) : (count : Nat) → Except Refusal (List Part)
  | 0 => .ok [⟨⟨0, headers⟩, 0, up headers, .constants⟩]
  | count + 1 => do
    let before ← parts file headers table pages count
    let new ← part file table pages count (stop before)
    .ok (before ++ [new])

/-- Whether an address is in an executable page of this part. -/
def Part.runs (p : Part) (address : Nat) : Bool :=
  p.access = .code ∧ p.first ≤ address / 4096 ∧ address / 4096 < p.stop

/-- Whether `length` bytes at an address were all given by this part's bytes in the file. -/
def Part.gives (p : Part) (address length : Nat) : Bool :=
  4096 * p.first ≤ address ∧ address + length ≤ 4096 * p.first + p.source.length

/-- Where in the file the bytes at an address are, by the last part that gives them. -/
def place (parts : List Part) (address length : Nat) : Option Nat :=
  parts.foldl (init := none) fun found p =>
    if p.gives address length then some (p.source.start + (address - 4096 * p.first)) else found

/-- The table of relocations that starts at an address. No bytes are no table. -/
def table (parts : List Part) (address length : Nat) : Except Refusal Cursor :=
  if length = 0 then .ok ⟨0, 0, 0, 0⟩
  else match place parts address length with
    | some at_ => .ok ⟨at_, at_, at_ + length, 0⟩
    | none => .error .malformed

/-- What a file says, in a place with room for so many parts. -/
def opened (room : Nat) (file : Bytes) : Except Refusal Program :=
  let signature := file.little 0x3c 4
  let optional := signature + 24
  let count := file.little (signature + 6) 2
  let optionalSize := file.little (signature + 20) 2
  let sections := optional + optionalSize
  let size := file.little (optional + 56) 4
  let headers := file.little (optional + 60) 4
  let subsystem := file.little (optional + 68) 2
  let directories := file.little (optional + 108) 4
  let entry := file.little (optional + 16) 4
  -- `MZ`, `PE`, AArch64, PE32+, and relocations that were not taken out.
  if file.little 0 2 ≠ 0x5a4d ∨ file.little signature 4 ≠ 0x4550 ∨
      file.little (signature + 4) 2 ≠ 0xaa64 ∨ file.little optional 2 ≠ 0x20b ∨
      file.little (signature + 22) 2 % 2 = 1 ∨ (subsystem ≠ 10 ∧ subsystem ≠ 11) then
    .error .foreign
  else if optionalSize < 112 ∨ (5 < directories ∧ optionalSize < 160) ∨
      headers < sections + 40 * count ∨ file.size < headers ∨ up size < up headers then
    .error .malformed
  else if room < count + 1 then .error .tooMany
  else do
    let parts ← parts file headers sections (up size) count
    if entry % 4 = 0 ∧ parts.any (·.runs entry) then
      let relocations ← table parts
        (if 5 < directories then file.little (optional + 152) 4 else 0)
        (if 5 < directories then file.little (optional + 156) 4 else 0)
      .ok ⟨up size, entry, file.little (optional + 24) 4 + 2 ^ 32 * file.little (optional + 28) 4,
        subsystem, up (file.little (optional + 32) 4), parts, relocations⟩
    else .error .malformed

/-! ## Relocations -/

/-- What comes next in the table. -/
inductive Next where
  /-- The word at this offset in the program has the address the program was linked for
  added in, and the table goes on from here. -/
  | word (offset : Nat) (from_ : Cursor)
  /-- The table ends. -/
  | finished
  /-- The table is not in the format, or names a word outside the program. -/
  | malformed
  deriving DecidableEq, Repr

/-- Goes on in the table to the next word to relocate, in at most so many looks. A block has an
address and its own size, 4 bytes each, and then entries of 2 bytes: 4 bits of type and 12
of offset. Type 0 fills a block up, and type 10 is a word of 64 bits. -/
def walk (file : Bytes) (pages : Nat) : (most : Nat) → Cursor → Next
  | 0, _ => .malformed
  | most + 1, c =>
    if c.at_ = c.stop then
      if c.at_ = c.last then .finished
      else
        let size := file.little (c.at_ + 4) 4
        if 8 ≤ size ∧ size % 2 = 0 ∧ c.at_ + size ≤ c.last then
          walk file pages most ⟨c.at_ + 8, c.at_ + size, c.last, file.little c.at_ 4⟩
        else .malformed
    else
      let entry := file.little c.at_ 2
      let offset := c.page + entry % 4096
      let c := { c with at_ := c.at_ + 2 }
      if entry / 4096 = 0 then walk file pages most c
      else if entry / 4096 = 10 ∧ offset + 8 ≤ 4096 * pages then .word offset c
      else .malformed

/-- The next word to relocate. Each look but the last reads 2 bytes or more. -/
def next (file : Bytes) (pages : Nat) (c : Cursor) : Next := walk file pages (c.last - c.at_ + 1) c

end LeanBoot.Spec.Loader

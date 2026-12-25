-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Loader

/-!
Prints programs, corrupted ones made from a fixed seed, and what the specification answers for
each, as decimal numbers. `src/programs.rs` reads them.
-/

open LeanBoot LeanBoot.Spec.Loader

/-- A little-endian number of `count` bytes. -/
def little (count value : Nat) : List UInt8 :=
  (List.range count).map fun i => (value / 256 ^ i % 256).toUInt8

/-- A section to write. -/
structure Section where
  /-- Its size in memory. -/
  size : Nat
  /-- Its address. -/
  address : Nat
  /-- Its bytes in the file. -/
  data : List UInt8
  /-- What it is: `0x60000020` for code, `0x40000040` for constants, `0xc0000040` for data. -/
  flags : Nat

/-- A program. The bytes of each section start at a multiple of 64. -/
def program (kind entry relocations length size : Nat) (sections : List Section) :
    Array UInt8 := Id.run do
  let pad := fun (bytes : List UInt8) => bytes ++ List.replicate ((64 - bytes.length % 64) % 64) 0
  let start := 64
  let table := start + 24 + 160
  let headers := (table + 40 * sections.length + 63) / 64 * 64
  let mut place := headers
  let mut listed := []
  let mut data := []
  for s in sections do
    listed := listed ++ List.replicate 8 0 ++ little 4 s.size ++ little 4 s.address ++
      little 4 s.data.length ++ little 4 place ++ List.replicate 12 0 ++ little 4 s.flags
    data := data ++ pad s.data
    place := place + (pad s.data).length
  let mz := little 2 0x5a4d ++ List.replicate 58 0 ++ little 4 start
  let coff := little 4 0x4550 ++ little 2 0xaa64 ++ little 2 sections.length ++
    List.replicate 12 0 ++ little 2 160 ++ little 2 0x206
  let optional := little 2 0x20b ++ List.replicate 14 0 ++ little 4 entry ++ little 4 0x1000 ++
    little 8 0x140000000 ++ little 4 4096 ++ little 4 64 ++ List.replicate 16 0 ++
    little 4 size ++ little 4 headers ++ little 4 0 ++ little 2 kind ++ little 2 0x160 ++
    List.replicate 36 0 ++ little 4 6 ++ List.replicate 40 0 ++ little 4 relocations ++
    little 4 length
  return (pad (mz ++ coff ++ optional ++ listed) ++ data).toArray

/-- A block of relocations. -/
def block (page : Nat) (entries : List Nat) : List UInt8 :=
  little 4 page ++ little 4 (8 + 2 * entries.length) ++ entries.flatMap (little 2)

/-- Bytes that differ. -/
def filler (count : Nat) : List UInt8 := (List.range count).map fun i => (7 * i + 3).toUInt8

/-- Programs in the format. -/
def programs : List (Array UInt8) :=
  let relocations := block 0x2000 [0xa000, 0xa008, 0xaff8, 0] ++ block 0x3000 [0xa123, 0] ++
    block 0x1000 [] ++ block 0x3000 [0, 0, 0xa7f8, 0]
  [program 10 0x1040 0x4000 relocations.length 0x5000
     [⟨200, 0x1000, filler 200, 0x60000020⟩, ⟨0x1000, 0x2000, filler 300, 0x40000040⟩,
      ⟨0x800, 0x3000, filler 100, 0xc0000040⟩, ⟨relocations.length, 0x4000, relocations, 0x42000040⟩],
   -- A driver with a gap between sections, a size of 0 in memory, and a section of no bytes.
   program 11 0x3000 0 0 0x9000
     [⟨0, 0x1000, filler 64, 0x40000040⟩, ⟨0, 0, [], 0xe0000000⟩,
      ⟨0x1800, 0x3000, filler 128, 0x60000020⟩, ⟨0x3000, 0x6000, [], 0xc0000080⟩],
   -- The table of relocations is part of the constants.
   program 10 0x1000 0x2010 20 0x3000
     [⟨64, 0x1000, filler 64, 0x60000020⟩,
      ⟨100, 0x2000, filler 16 ++ block 0x2000 [0xa000, 0xa010, 0xa020, 0xa030, 0xa040, 0xa050], 0x40000040⟩]]

/-- The next number of a fixed sequence. -/
def random (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A number below `bound`. -/
def below (bound : Nat) : StateM UInt64 Nat := do
  modify random
  return ((← get) >>> 33).toNat % bound

/-- One of a list. -/
def oneOf (values : Array Nat) : StateM UInt64 Nat := return values[← below values.size]!

/-- A corrupted program: which, how many of its bytes there are, the parts there is room for,
and new bytes. -/
structure Case where
  /-- The program. -/
  program : Nat
  /-- Its length, or fewer. -/
  size : Nat
  /-- The parts there is room for. -/
  room : Nat
  /-- The bytes that change, in order. -/
  changes : List (Nat × Nat)

/-- Makes a case. Most changes hit a field that the loader reads. -/
def makeCase (programs : Array (Array UInt8)) : StateM UInt64 Case := do
  let which ← oneOf #[0, 0, 0, 1, 1, 2]
  let bytes := programs[which]!
  let mut size := bytes.size
  if (← below 12) = 0 then size ← below (bytes.size + 1)
  let mut room := 6
  if (← below 12) = 0 then room ← below 7
  let mut changes := []
  for _ in [0:1 + (← below 2)] do
    let field ← match ← below 10 with
      | 0 => oneOf #[0, 0x3c, 64, 68, 70, 84, 86, 88]
      | 1 | 2 => oneOf #[104, 112, 120, 144, 148, 156, 196, 240, 244]
      | 3 | 4 | 5 => pure (248 + 40 * (← below 4) + (← oneOf #[8, 12, 16, 20, 36]))
      | 6 | 7 | 8 => pure (bytes.size - 64 + (← below 64))
      | _ => below bytes.size
    let at_ := field + (← oneOf #[0, 0, 1, 1, 2, 3])
    let old := (bytes.getD at_ 0).toNat
    let value ← match ← below 4 with
      | 0 => below 256
      | 1 => pure ((old + 1) % 256)
      | 2 => pure (old ^^^ 2 ^ (← below 8))
      | _ => oneOf #[0, 1, 2, 8, 16, 32, 64, 128, 0xa0, 255]
    if at_ < bytes.size then changes := (at_, value) :: changes
  return ⟨which, size, room, changes⟩

/-- The words to relocate and why there are no more: 1 at the end, 2 for a refusal. -/
partial def gather (file : Bytes) (pages : Nat) (c : Cursor) : List Nat × Nat :=
  match next file pages c with
  | .word offset c => let (l, e) := gather file pages c; (offset :: l, e)
  | .finished => ([], 1)
  | .malformed => ([], 2)

/-- An answer in words. -/
def numbers (file : Bytes) : Except Refusal Program → List Nat
  | .error .foreign => [1]
  | .error .malformed => [2]
  | .error .writableCode => [3]
  | .error .tooMany => [4]
  | .ok p =>
    let (words, last) := gather file p.pages p.relocations
    [0, p.pages, p.entry, p.base, p.subsystem, p.align, p.parts.length] ++
      p.parts.flatMap (fun q => [q.source.start, q.source.length, q.first, q.pages,
        match q.access with | .constants => 0 | .data => 1 | .code => 2]) ++
      words.length :: words ++ [last]

/-- The specification's answer for some bytes. -/
def answer (bytes : Array UInt8) (size room : Nat) : List Nat :=
  let file : Bytes := ⟨size, fun i => if i < size then bytes.getD i 0 else 0⟩
  numbers file (opened room file)

/-- A line of numbers. -/
def line (values : List Nat) : String := " ".intercalate (values.map toString)

/-- Prints the programs with their answers, then the cases. -/
def main : IO Unit := do
  let programs := programs.toArray
  IO.println (line [programs.size])
  for p in programs do
    IO.println (line (p.size :: p.toList.map (·.toNat)))
    IO.println (line (answer p p.size 6))
  let mut seed : UInt64 := 20261224
  let mut cases := #[]
  for _ in [0:4000] do
    let (c, s) := (makeCase programs).run seed
    seed := s
    cases := cases.push c
  let groups := (List.range 40).map fun g => cases.extract (100 * g) (100 * g + 100)
  let tasks := groups.map fun group => Task.spawn fun _ => group.map fun c =>
    let bytes := c.changes.foldl (fun b (i, v) => b.setIfInBounds i v.toUInt8) programs[c.program]!
    line ([c.program, c.size, c.room, c.changes.length] ++
      c.changes.flatMap (fun (i, v) => [i, v]) ++ answer bytes c.size c.room)
  IO.println (line [cases.size])
  for task in tasks do
    for text in task.get do IO.println text

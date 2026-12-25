-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Crc32
import LeanBoot.Spec.Partition

/-!
Prints partition tables, corrupted ones made from a fixed seed, and what the specification answers
for each, as decimal numbers. `src/partitions.rs` reads them.
-/

open LeanBoot LeanBoot.Spec.Partition
open LeanBoot.Partition (crc32)

/-- A little-endian number of `count` bytes. -/
def little (count value : Nat) : List UInt8 :=
  (List.range count).map fun i => (value / 256 ^ i % 256).toUInt8

/-- An array as the specification sees it. -/
def view (a : Array UInt8) : Bytes := ⟨a.size, fun i => a.getD i 0⟩

/-- The checksum of an array. -/
def sum (a : Array UInt8) : Nat := (crc32 a.toList).toNat

/-- The bytes of a header over which it has its checksum. -/
def summed (block : Array UInt8) : Array UInt8 :=
  block.extract 0 16 ++ #[0, 0, 0, 0] ++ block.extract 20 ((headerSize (view block)).getD 20)

/-- An entry of a GPT, of `each` bytes. A partition with no blocks is not in use. -/
def gptBytes (each i first count : Nat) : List UInt8 :=
  if count = 0 then List.replicate each 0
  else (List.range 16).map (fun j => (j + 1).toUInt8) ++
    (List.range 16).map (fun j => (17 * i + 3 * j + 5).toUInt8) ++
    little 8 first ++ little 8 (first + count - 1) ++ List.replicate (each - 48) 0

/-- A header and its entries, for a disk with this last usable block. -/
def gptTable (size lba last each : Nat) (parts : List (Nat × Nat)) :
    Array UInt8 × Array UInt8 :=
  let entries := (parts.zipIdx.flatMap fun ((a, b), i) => gptBytes each i a b).toArray
  let start := "EFI PART".toUTF8.toList ++ little 4 0x10000 ++ little 4 size
  let rest := little 4 0 ++ little 8 lba ++ little 8 7 ++ little 8 34 ++ little 8 last ++
    List.replicate 16 9 ++ little 8 2 ++ little 4 parts.length ++ little 4 each ++
    little 4 (sum entries) ++ List.replicate 420 0
  let zero := (start ++ little 4 0 ++ rest).toArray
  ((start ++ little 4 (sum (summed zero)) ++ rest).toArray, entries)

/-- The headers with their entries. -/
def tables : Array (Array UInt8 × Array UInt8) :=
  #[gptTable 92 1 966 128 [(34, 100), (0, 0), (500, 467), (134, 1), (200, 300), (0, 0)],
    gptTable 512 1023 989 256 [(40, 8), (34, 6), (48, 900)]]

/-- A classic MBR. -/
def mbrBytes (parts : List (Nat × Nat × Nat)) : Array UInt8 :=
  let entry : Nat × Nat × Nat → List UInt8 := fun (kind, first, count) =>
    [0, 1, 2, 3, kind.toUInt8, 4, 5, 6] ++ little 4 first ++ little 4 count
  let end_ : List UInt8 := [0x55, 0xaa]
  (List.replicate 440 0xfa ++ little 4 0xdeadbeef ++ little 2 0 ++ parts.flatMap entry ++
    end_).toArray

/-- The blocks that are read as an MBR. -/
def mbrs : Array (Array UInt8) :=
  #[mbrBytes [(12, 1, 200), (0x83, 300, 700), (0, 0, 0), (0xef, 201, 99)],
    mbrBytes [(0, 0, 0), (0, 5, 5), (7, 0, 0), (0x83, 1023, 1)]]

/-- The next number of a fixed sequence. -/
def random (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A number below `bound`. -/
def below (bound : Nat) : StateM UInt64 Nat := do
  modify random
  return ((← get) >>> 33).toNat % bound

/-- One of a list. -/
def oneOf (values : Array Nat) : StateM UInt64 Nat := return values[← below values.size]!

/-- New values for some of the bytes that these places are near. -/
def someChanges (a : Array UInt8) (places : Array Nat) (most : Nat) :
    StateM UInt64 (List (Nat × Nat)) := do
  let mut changes := []
  for _ in [0:← below (most + 1)] do
    let at_ := (← oneOf places) + (← oneOf #[0, 0, 0, 1, 1, 2, 3, 7])
    let old := (a.getD at_ 0).toNat
    let value ← match ← below 5 with
      | 0 => below 256
      | 1 => pure ((old + 1) % 256)
      | 2 => pure ((old + 255) % 256)
      | 3 => pure (old ^^^ 2 ^ (← below 8))
      | _ => oneOf #[0, 1, 2, 128, 255]
    if at_ < a.size then changes := (at_, value) :: changes
  return changes

/-- The changes made. -/
def change (a : Array UInt8) (changes : List (Nat × Nat)) : Array UInt8 :=
  changes.foldl (fun b (i, v) => b.setIfInBounds i v.toUInt8) a

/-- A line of numbers. -/
def line (values : List Nat) : String := " ".intercalate (values.map toString)

/-- Some changes, as numbers. -/
def told (changes : List (Nat × Nat)) : List Nat :=
  changes.length :: changes.flatMap fun (i, v) => [i, v]

/-- What was listed, as numbers. -/
def listed : Except Refusal (List Entry) → List Nat
  | .error .invalid => [1]
  | .error .refused => [2]
  | .ok l =>
    let used := l.zipIdx.filter fun (e, _) => e.span.length ≠ 0
    [0, used.length] ++ used.flatMap fun (e, i) =>
      [i + 1, e.span.start, e.span.length, e.signature.1, e.signature.2]

/-- How many blocks a disk has, most often the right number. -/
def someBlocks : StateM UInt64 Nat :=
  oneOf #[1024, 1024, 1024, 1024, 1025, 1000, 500, 1, 0, 2 ^ 64 - 1]

/-- A GPT: which, its changes, the disk, the room, the checksums that the core is told, and the
answers. -/
def gptCase : StateM UInt64 (List Nat) := do
  let which ← below tables.size
  let (block, entries) := tables[which]!
  let c1 ← someChanges block #[0, 8, 12, 16, 24, 40, 48, 72, 80, 84, 88] 2
  let each := if which = 0 then 128 else 256
  let c2 ← someChanges entries ((Array.range 6).flatMap fun i =>
    #[each * i, each * i + 32, each * i + 32, each * i + 40, each * i + 40, each * i + 16]) 2
  let (block, entries) := (change block c1, change entries c2)
  let size ← if (← below 20) = 0 then below entries.size else pure entries.size
  let entries := entries.extract 0 size
  let blocks ← someBlocks
  let lba ← if (← below 12) = 0 then below 3 else pure (if which = 0 then 1 else 1023)
  let room ← oneOf #[8, 8, 8, 8, 6, 3, 0]
  -- Most often the checksums are taken for right, so that what is behind them is seen.
  let b := view block
  let true1 := sum (summed block)
  let true2 := sum entries
  let sum1 := if (← below 4) = 0 then true1 else b.little 16 4
  let sum2 := if (← below 4) = 0 then true2 else b.little 88 4
  let answer := match header room blocks lba sum1 b with
    | .error .invalid => [1]
    | .error .refused => [2]
    | .ok h => [0, h.place, h.count * h.each] ++ listed (gpt h sum2 (view entries))
  return [1, which] ++ told c1 ++ told c2 ++ [size, blocks, lba, room, sum1, sum2] ++
    [(headerSize b).getD 0, true1, true2] ++ answer

/-- An MBR in the same way. -/
def mbrCase : StateM UInt64 (List Nat) := do
  let which ← below mbrs.size
  let c ← someChanges mbrs[which]! ((Array.range 4).flatMap (fun i =>
    #[450 + 16 * i, 454 + 16 * i, 458 + 16 * i]) ++ #[440, 510]) 3
  let c ← if (← below 10) = 0 then pure ((450 + 16 * (← below 4), 0xee) :: c) else pure c
  let blocks ← someBlocks
  let room ← oneOf #[8, 8, 8, 6, 3, 0]
  let block := view (change mbrs[which]! c)
  return [2, which] ++ told c ++ [blocks, room] ++ listed (mbr room blocks block)

/-- Prints the tables, then the cases. -/
def main : IO Unit := do
  let print := fun (a : Array UInt8) => IO.println (line (a.size :: a.toList.map (·.toNat)))
  for (a, b) in tables do
    print a
    print b
  for a in mbrs do print a
  let mut seed : UInt64 := 20261226
  let mut tasks := #[]
  for i in [0:40] do
    let mine := seed + i.toUInt64 * 0x9e3779b97f4a7c15
    tasks := tasks.push (Task.spawn fun _ => Id.run do
      let mut s := random mine
      let mut lines := #[]
      for j in [0:100] do
        let (l, s') := (if j % 4 = 0 then mbrCase else gptCase).run s
        s := s'
        lines := lines.push (line l)
      return lines)
  for task in tasks do
    for text in task.get do IO.println text
  IO.println "0"

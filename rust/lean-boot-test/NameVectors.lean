-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Names

/-!
Prints directories, corrupted ones made from a fixed seed, and what the specification answers for
each, as decimal numbers. `src/names.rs` reads them.
-/

open LeanBoot LeanBoot.Spec.Names

/-- A little-endian number of `count` bytes. -/
def little (count value : Nat) : List UInt8 :=
  (List.range count).map fun i => (value / 256 ^ i % 256).toUInt8

/-- An array as the specification sees it. -/
def view (a : Array UInt8) : Bytes := ⟨a.size, fun i => a.getD i 0⟩

/-- The letters of a name. -/
def units (s : String) : List Nat := s.toList.map (·.toNat)

/-- The slot of a file with this short name of 11 letters. -/
def shortSlot (name : String) (attributes case first size : Nat) : List UInt8 :=
  (units name).map (·.toUInt8) ++ [attributes.toUInt8, case.toUInt8, 100] ++ little 4 0x5d9a6b21 ++
    little 2 0x5d9b ++ little 2 (first / 65536) ++ little 4 0x5d9c7c31 ++ little 2 first ++
    little 4 size

/-- The slots of a long name, before the slot of its short one. -/
def longSlots (long : List Nat) (short : String) : List UInt8 :=
  let sum := checksum (view (shortSlot short 0 0 0 0).toArray) 0
  let parts := (long.length + 12) / 13
  let padded := long ++ (if long.length % 13 = 0 then [] else [0]) ++ List.replicate 13 0xffff
  (List.range parts).reverse.flatMap fun p =>
    let part := (padded.drop (13 * p)).take 13
    let bytes := part.flatMap (little 2)
    [(p + 1 + if p + 1 = parts then 64 else 0).toUInt8] ++ bytes.take 10 ++ [15, 0, sum.toUInt8] ++
      (bytes.drop 10).take 12 ++ [0, 0] ++ bytes.drop 22

/-- The directories. -/
def directories : Array (Array UInt8) :=
  let long := (List.range 255).map fun i => 97 + i % 26
  #[(shortSlot "LEAN BOOT  " 8 0 0 0 ++ shortSlot ".          " 16 0 7 0 ++
      shortSlot "..         " 16 0 0 0 ++ longSlots (units "grubaa64.efi.signed") "GRUBAA~1SIG" ++
      shortSlot "GRUBAA~1SIG" 32 0 70000 12345 ++ shortSlot "README  TXT" 33 24 9 1 ++
      shortSlot "\u00e5OLD    BAK" 32 0 3 3 ++ longSlots (units "Größe") "GR__E      " ++
      shortSlot "GR__E      " 16 8 65539 0 ++ List.replicate 64 0).toArray,
    (longSlots long "LONG    X  " ++ shortSlot "LONG    X  " 32 16 5 4294967295 ++
      longSlots (long.take 13) "THIRTEEN   " ++ shortSlot "THIRTEEN   " 32 0 6 6 ++
      shortSlot "\u0005A B    C D" 32 0 1 1 ++ shortSlot "VOLUME NAME" 40 0 0 0).toArray]

/-- Names to look for. -/
def wantedNames : Array (List Nat) :=
  #[units "GRUBAA64.EFI.SIGNED", units "grubaa~1.sig", units "readme.txt", units "README.TXT ",
    units "gRÖßE", units "GRÖ÷E", units "gr__e", units ".", units "..", [], units "long.x",
    (List.range 255).map fun i => 65 + i % 26, (List.range 256).map fun i => 65 + i % 26,
    units "abcdefghijklm", units "åa b.c d", units "volume name", units "lean boot"]

/-- The next number of a fixed sequence. -/
def random (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A number below `bound`. -/
def below (bound : Nat) : StateM UInt64 Nat := do
  modify random
  return ((← get) >>> 33).toNat % bound

/-- One of a list. -/
def oneOf (values : Array Nat) : StateM UInt64 Nat := return values[← below values.size]!

/-- New values for some bytes, most often for those that decide something. -/
def someChanges (a : Array UInt8) (most : Nat) : StateM UInt64 (List (Nat × Nat)) := do
  let mut changes := []
  for _ in [0:← below (most + 1)] do
    let at_ := 32 * (← below (a.size / 32)) +
      (← match ← below 4 with | 0 => below 32 | _ => oneOf #[0, 0, 0, 7, 8, 10, 11, 11, 12, 13])
    let old := (a.getD at_ 0).toNat
    let value ← match ← below 5 with
      | 0 => below 256
      | 1 => pure ((old + 1) % 256)
      | 2 => pure (old ^^^ 2 ^ (← below 8))
      | _ => oneOf #[0, 5, 15, 0xe5, 32, 65, 255]
    changes := (at_, value) :: changes
  return changes

/-- A line of numbers. -/
def line (values : List Nat) : String := " ".intercalate (values.map toString)

/-- An entry as numbers. -/
def told (e : Entry) : List Nat :=
  [e.slot, e.attributes, e.first, e.size, e.created, e.written, e.read, e.long.length] ++ e.long ++
    [e.short.length] ++ e.short

/-- A directory: which, its changes, how much of it there is, and what is found from a slot on. For
each entry it says which of the names are its own. -/
def someCase : StateM UInt64 (List Nat) := do
  let which ← below directories.size
  let whole := directories[which]!
  let changes ← someChanges whole 3
  let size ← if (← below 10) = 0 then below (whole.size + 1) else pure whole.size
  let a := changes.foldl (fun b (i, v) => b.setIfInBounds i v.toUInt8) whole
  let b := view (a.extract 0 size)
  let (wide, label) := (decide ((← below 2) = 0), decide ((← below 5) = 0))
  let mut slot ← match ← below 10 with
    | 0 => oneOf #[1, 2, 5, whole.size / 32, 2 ^ 59, 2 ^ 64 - 1]
    | _ => pure 0
  let mut out := [which, changes.length] ++ changes.flatMap (fun (i, v) => [i, v]) ++
    [size, wide.toNat, label.toNat, slot]
  for _ in [0:40] do
    match next b wide label slot with
    | none => return out ++ [0]
    | some e =>
      let mine := (List.range wantedNames.size).filter fun i =>
        wantedNames[i]!.length ≤ 255 && same wantedNames[i]! e.long e.short
      out := out ++ [1] ++ told e ++ (mine.length :: mine)
      slot := e.slot + 1
  return out ++ [0]

/-- Prints the directories and the names, then the cases. -/
def main : IO Unit := do
  for a in directories do IO.println (line (a.size :: a.toList.map (·.toNat)))
  IO.println (line [wantedNames.size])
  for n in wantedNames do IO.println (line (n.length :: n))
  let mut tasks := #[]
  for i in [0:40] do
    let mine : UInt64 := 20261229 + i.toUInt64 * 0x9e3779b97f4a7c15
    tasks := tasks.push (Task.spawn fun _ => Id.run do
      let mut s := random mine
      let mut lines := #[]
      for _ in [0:40] do
        let (l, s') := someCase.run s
        s := s'
        lines := lines.push (line l)
      return lines)
  IO.println (line [1600])
  for task in tasks do
    for text in task.get do IO.println text

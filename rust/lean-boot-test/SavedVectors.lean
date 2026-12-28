-- SPDX-License-Identifier: MIT
import LeanBoot.SavedVariables.Spec

/-!
Prints what the specification says of the starts of disks and of the numbers of copies, and then the
lives of disks with variables, made from a fixed seed, as decimal numbers. `src/saved.rs` reads them.

In a life the firmware starts, writes some variables and saves them, again and again. Some saves are cut
off, and some words on the disk are changed. A change of a word often comes with the checksum that is
right for it, so that the rest of a copy is looked at too.
-/

open LeanBoot LeanBoot.Spec.Variables LeanBoot.Spec.SavedVariables
open LeanBoot.SavedVariables (Disk)

deriving instance Inhabited for Entry

/-- The next number of a fixed sequence. -/
def step (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- Random numbers, and the lines printed so far. -/
abbrev Make := StateM (UInt64 × Array String)

/-- A number below `bound`. -/
def below (bound : Nat) : Make Nat := do
  modify fun (s, l) => (step s, l)
  return ((← get).1 >>> 33).toNat % bound

/-- Prints numbers. -/
def print (values : List Nat) : Make Unit :=
  modify fun (s, l) => (s, l.push (" ".intercalate (values.map toString)))

/-- One more number in a checksum. -/
def mix (h : UInt64) (x : UInt64) : UInt64 := ((h <<< 5 ||| h >>> 59) ^^^ x) * 0x517cc1b727220a95

/-- A checksum of a variable. -/
def sumOf (h : UInt64) (e : Entry) : UInt64 :=
  let h := [e.vendor.1, e.vendor.2, e.attributes, e.name.length.toUInt64, e.data.length.toUInt64].foldl mix h
  (e.name ++ e.data).foldl (fun h b => mix h b.toUInt64) h

/-- How many words the variables of a store take, how many there are, and a checksum of them. -/
def look (s : State) : List Nat :=
  [total s.entries, s.entries.length, (s.entries.foldl sumOf 0).toNat]

/-- The bytes that are written: so many, from a first one on. -/
def bytes (length first : Nat) : List UInt8 := (List.range length).map fun i => (first + 7 * i).toUInt8

/-- The start of a disk with the mark, and zeros up to its size. -/
def mark (size : Nat) : List UInt8 :=
  "lean-boot values".toUTF8.toList ++ [1] ++ List.replicate (size - 17) 0

/-- What a disk starts with, and what the specification says of it. -/
def start (b : List UInt8) : Make Unit :=
  let file : Bytes := ⟨b.length, fun i => b.getD i 0⟩
  let answer := match kind file with
    | .foreign => 0 | .ours => 1 | .blank => 2
  print (1 :: b.length :: b.map (·.toNat) ++ [answer])

/-- A name. One has half a letter, one a letter that is zero, one is long, and the last is empty. -/
def names : Array (List UInt8) := #[[66, 0], [66, 0, 111, 0, 111, 0, 116, 0], [0, 1, 1, 0], [66, 0, 111, 0, 111, 0],
  [66, 0, 111, 0, 7], [66, 0, 0, 0, 67, 0], bytes 22 1, [66, 0, 1, 0, 1, 0, 1, 0, 0, 0], []]

/-- The words of a place. -/
abbrev Words := Array UInt64

/-- The disk that some words are. Zeros come after them. -/
def diskOf (places : Words × Words) : Disk := ⟨fun i => places.1.getD i 0, fun i => places.2.getD i 0⟩

/-- Changes a word of a place. -/
def poke (places : Words × Words) (second : Bool) (i : Nat) (x : UInt64) : Make (Words × Words) := do
  print [13, if second then 1 else 0, i, x.toNat]
  return if second then (places.1, places.2.set! i x) else (places.1.set! i x, places.2)

/-- Changes some word of a place, and most of the time makes the checksum right again. -/
def damage (places : Words × Words) (second : Bool) : Make (Words × Words) := do
  let words := if second then places.2 else places.1
  let used := (words.getD 2 0).toNat
  -- More often one of the first words of a copy or of its first variable.
  let i ← if (← below 3) = 0 then below (min used (words.size - 3) + 3) else below 9
  let old := words.getD i 0
  let x := match ← below 8 with
    | 0 => 0 | 1 => old + 1 | 2 => old - 1 | 3 => old + 8 | 4 => 0xffffffffffffffff
    | 5 => old ^^^ 0x8000000000000000 | 6 => old ^^^ 0x0100000000000000 | _ => old ^^^ 3
  let places ← poke places second i x
  if (← below 5) = 0 then return places
  let words := if second then places.2 else places.1
  let used := (words.getD 2 0).toNat
  if words.size < used + 3 then return places
  poke places second 0 (sum ((words.toList.drop 1).take (used + 2)))

/-- One life. -/
def life (room starts : Nat) (all : Bool) : Make Unit := do
  print [3, room, if all then 1 else 0]
  let blank := Array.replicate (capacity room + 3) 0
  let mut places : Words × Words := (blank, blank)
  if (← below 3) = 0 then
    -- The numbers go round here.
    let number : UInt64 := 0 - (← below 4).toUInt64
    for (i, x) in (image number []).zipIdx.map fun (x, i) => (i, x) do places ← poke places false i x
  for _ in [0:starts] do
    let (s, place) := load room all (diskOf places)
    print ([10, if place.second then 1 else 0, place.number.toNat] ++ look s)
    let mut s := s
    let mut place := place
    for _ in [0:(← below 3) + 1] do
      for _ in [0:← below 5] do
        let e := s.entries[← below (s.entries.length + 1)]?
        let vendor : Id := (#[1, 0x8c2b0398e000330d][← below 2]!, 5)
        let (vendor, name) := (e.map fun e => (e.vendor, e.name)).getD (vendor, names[← below names.size]!)
        let attributes : UInt64 := (e.map (·.attributes)).getD #[7, 7, 7, 3, 3, 6, 2, 0x27][← below 8]!
        let length ← if (← below 6) = 0 then pure 0 else (· + 1) <$> below (min (8 * largest room) 60)
        let length := if room > 1000 ∧ (← below 2) = 0 then 8 * largest room - 80 - length else length
        let first ← below 256
        let more := (← below 4) = 0
        print ([11, vendor.1.toNat, vendor.2.toNat, name.length] ++ name.map (·.toNat) ++
          [attributes.toNat, if more then 1 else 0, length, first])
        s := (write room s more ⟨vendor, name, attributes, bytes length first⟩).1
      if (← below 9) = 0 then
        s := s.close
        print [15]
      let (second, words, after) := save room all place s
      let written ← if (← below 3) = 0 then below words.length else pure words.length
      print [12, if second then 1 else 0, words.length, (words.foldl mix 0).toNat, if after.second then 1 else 0,
        after.number.toNat, written]
      let put := fun (old : Words) => (words.take written).toArray ++ old.extract written old.size
      places := if second then (places.1, put places.2) else (put places.1, places.2)
      place := after
      -- After one that was cut off, the firmware does not run on.
      if written < words.length then break
    if (← below 2) = 0 then places ← damage places (!place.second)
    if (← below 6) = 0 then places ← damage places place.second
  print [14]

/-- The first part: starts of disks, and numbers. -/
def small : Make Unit := do
  for size in [0, 1, 23, 24, 25, 64] do
    start (List.replicate size 0)
    start ((mark 64).take size)
    if size > 0 then
      start ((List.replicate size 0).set (size - 1) 1)
      start ((mark size).set (← below 24) 9)
  let numbers : List UInt64 := [0, 1, 2, 0x7fffffffffffffff, 0x8000000000000000, 0x8000000000000001, 0xffffffffffffffff]
  for a in numbers do
    for b in numbers do print [2, a.toNat, b.toNat, if newer a b then 1 else 0]

/-- Prints all. -/
def main : IO Unit := do
  let mut tasks := #[Task.spawn fun _ => ((small.run (3, #[])).2.2)]
  let mut seed : UInt64 := 20261228
  for i in [0:120] do
    seed := step seed
    let mine := seed
    let (room, starts) := if i % 40 = 39 then (12288, 3) else (#[24, 90, 400, 90][i % 4]!, 12)
    tasks := tasks.push (Task.spawn fun _ => ((life room starts (i % 3 ≠ 0)).run (mine, #[])).2.2)
  for task in tasks do
    for text in task.get do IO.println text
  IO.println "0"

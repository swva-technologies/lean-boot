-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Variables

/-!
Prints the lives of stores of variables, made from a fixed seed, with what the specification
answers to each call and what the store shows after it, as decimal numbers. `src/variables.rs`
reads them.

Vendors, names and attributes come from small sets, so that most calls hit something. What is
written is a sequence that its length and first byte give.
-/

open LeanBoot.Spec.Variables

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

/-- A checksum of bytes. -/
def sum (h : UInt64) (bytes : List UInt8) : UInt64 := bytes.foldl (fun h b => mix h b.toUInt64) h

/-- A checksum of a variable. -/
def sumOf (h : UInt64) (e : Entry) : UInt64 :=
  let h := [e.vendor.1, e.vendor.2, e.attributes, e.name.length.toUInt64, e.data.length.toUInt64].foldl mix h
  sum (sum h e.name) e.data

/-- What the store shows: how many words its variables take, how many can be seen, and a checksum of
those. -/
def look (s : State) : List Nat :=
  let seen := s.entries.filter s.shows
  [total s.entries, seen.length, (seen.foldl sumOf 0).toNat]

/-- The bytes that are written: so many, from a first one on. -/
def bytes (length first : Nat) : List UInt8 := (List.range length).map fun i => (first + 7 * i).toUInt8

/-- A vendor. Some differ in only one half. -/
def someVendor : Make Id := do
  let halves := #[0x11d293ca8be4df61, 0x8c2b0398e000330d, 1]
  return (halves[← below 3]!, halves[← below 3]!)

/-- A name. One is the front part of another, and one is empty. -/
def someName : Make (List UInt8) := do
  let names : Array (List UInt8) := #[[66, 0, 111, 0, 111, 0, 116, 0], [66, 0, 111, 0], [66, 0, 111, 0, 111, 0],
    [66, 0, 111, 0, 111, 0, 116, 0, 49, 0], [66, 0, 111, 0, 111, 0, 116, 1], [7], []]
  return names[(← below names.size) % (← below names.size).succ]!

/-- Attributes, more often some that can be read. -/
def someAttributes : Make UInt64 := return #[7, 6, 2, 3, 7, 6, 0, 1, 0x8000000000000006, 7][← below 10]!

/-- How many bytes to write in a store of so many words. -/
def someLength (room : Nat) : Make Nat := do
  match ← below 12 with
  | 0 => return 0
  | 1 | 2 | 3 | 4 => below 20
  | 5 | 6 => below (8 * min room 300 / 3 + 1)
  | 7 => return 8 * (largest room - 5) - (← below 30)
  | 8 => return 8 * (largest room - 6)
  | _ => below 100

/-- A vendor and a name, more often those of a variable that is there. -/
def someKey (s : State) : Make (Id × List UInt8) := do
  if s.entries.isEmpty ∨ (← below 3) = 0 then return (← someVendor, ← someName)
  let e := s.entries[← below s.entries.length]!
  return (e.vendor, e.name)

/-- A name as numbers. -/
def numbers (name : List UInt8) : List Nat := name.length :: name.map (·.toNat)

/-- One life. -/
def life (room calls : Nat) : Make Unit := do
  print [0, room]
  let mut s := fresh
  let close := calls - (← below 30)
  for i in [0:calls] do
    let (vendor, name) ← someKey s
    let key := vendor.1.toNat :: vendor.2.toNat :: numbers name
    let which ← below 9
    match if i = close then 0 else which + 1 with
    | 0 =>
      s := s.close
      print (4 :: look s)
    | 1 | 2 =>
      let e := s.find vendor name
      print (2 :: key ++ [if e.isSome then 0 else 1, ((e.map (sumOf 0)).getD 0).toNat])
    | 3 =>
      let answer := match s.next vendor name with
        | none => [1, 0]
        | some none => [2, 0]
        | some (some e) => [0, (sumOf 0 e).toNat]
      print (3 :: key ++ answer)
    | _ =>
      -- An empty name asks for the first variable, so none is written with it.
      let name := if name = [] then [7] else name
      let key := vendor.1.toNat :: vendor.2.toNat :: numbers name
      let other ← someAttributes
      let differs := (← below 6) = 0
      let attributes := match s.entries.find? (·.is vendor name) with
        | some e => if differs then other else e.attributes
        | none => other
      let length ← someLength room
      let first ← below 256
      let more := (← below 4) = 0
      let (s', answer) := write room s more ⟨vendor, name, attributes, bytes length first⟩
      let status := match answer with
        | .done => 0 | .missing => 1 | .different => 2 | .full => 3 | .ended => 4
      print (1 :: key ++ [attributes.toNat, if more then 1 else 0, length, first, status] ++ look s')
      s := s'
  print [5]

/-- Prints the lives. -/
def main : IO Unit := do
  let mut tasks := #[]
  let mut seed : UInt64 := 20261225
  for i in [0:80] do
    seed := step seed
    let mine := seed
    let (room, calls) := if i % 16 = 15 then (12288, 100) else (#[0, 24, 90, 400, 90][i % 5]!, 120)
    tasks := tasks.push (Task.spawn fun _ => ((life room calls).run (mine, #[])).2.2)
  for task in tasks do
    for text in task.get do IO.println text
  IO.println "6"

-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Handles

/-!
Prints the lives of tables of handles, made from a fixed seed, with what the specification
answers to each call and a checksum of the table after it, as decimal numbers.
`src/handles.rs` reads them.

Handles, protocols and interfaces come from small sets, so that most calls hit something.
-/

open LeanBoot LeanBoot.Handles LeanBoot.Spec.Handles

deriving instance Inhabited for Row

/-- The next number of a fixed sequence. -/
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- Random numbers, and the lines printed so far. -/
abbrev Make := StateM (UInt64 × Array String)

/-- A number below `bound`. -/
def below (bound : Nat) : Make Nat := do
  modify fun (s, l) => (next s, l)
  return ((← get).1 >>> 33).toNat % bound

/-- Prints numbers. -/
def print (values : List Nat) : Make Unit :=
  modify fun (s, l) => (s, l.push (" ".intercalate (values.map toString)))

/-- An answer as the core gives it: a status and a number. -/
def reply : Answer → List Nat
  | .done => [0, 0]
  | .created h => [0, h.toNat]
  | .found interface => [0, interface]
  | .unknown => [1, 0]
  | .missing => [2, 0]
  | .taken => [3, 0]
  | .full => [4, 0]

/-- The number of entries, and a checksum of them. -/
def look (s : State) : List Nat :=
  let mix := fun (h : UInt64) (x : Nat) => ((h <<< 5 ||| h >>> 59) ^^^ x.toUInt64) * 0x517cc1b727220a95
  let sum := s.rows.foldl (init := 0) fun h r =>
    [r.handle.toNat, r.id.1.toNat, r.id.2.toNat, r.interface].foldl mix h
  [s.rows.length, sum.toNat]

/-- A protocol. Some differ in only one half. -/
def someId : Make Id := do
  let halves := #[0x11d295625b1b31a1, 0x3b7269c9a0003f8e, 1, 0]
  return (halves[← below 4]!, halves[← below 4]!)

/-- An interface. -/
def someInterface : Make Nat := return #[0, 1, 0x40001000, 2 ^ 64 - 1][← below 4]!

/-- A handle, seldom one that was never given. -/
def someHandle (s : State) : Make UInt64 := do
  if (← below 10) = 0 then return #[0, s.next, s.next + 1, 0 - 1, 2 ^ 63][← below 5]!
  return ((← below s.next.toNat) + 1).toUInt64

/-- A call, as its numbers and as the specification has it. In a large table less is taken out,
so that it grows. -/
def someCall (large : Bool) (s : State) : Make (List Nat × Call UInt64 Id) := do
  let handle ← someHandle s
  let id ← someId
  let interface ← someInterface
  -- Most of what is taken out or changed is there.
  let row : Entry ← if s.rows.isEmpty ∨ (← below 4) = 0 then pure ⟨handle, id, interface⟩
    else pure s.rows[← below s.rows.length]!
  let words := fun (h : UInt64) (id : Id) => [h.toNat, id.1.toNat, id.2.toNat]
  match ← below (if large then 10 else 14) with
  | 0 | 1 | 2 => return ([1, id.1.toNat, id.2.toNat, interface], .create id interface)
  | 3 | 4 | 5 | 6 => return (2 :: words handle id ++ [interface], .install handle id interface)
  | 7 =>
    let new ← someInterface
    return (4 :: words row.handle row.id ++ [row.interface, new],
      .replace row.handle row.id row.interface new)
  | 8 => return (5 :: words row.handle row.id, .find row.handle row.id)
  | _ => return (3 :: words row.handle row.id ++ [row.interface],
      .uninstall row.handle row.id row.interface)

/-- One life. -/
def life : Make Unit := do
  let room := #[1, 6, 24, entries][← below 4]!
  print [0, room]
  let mut s := fresh
  for _ in [0:if room = entries then 900 else 80] do
    let (words, call) ← someCall (room = entries) s
    let (s', answer) := step room s call
    print (words ++ reply answer ++ look s')
    s := s'
  print [6]

/-- Prints how many entries the firmware keeps room for, then the lives. -/
def main : IO Unit := do
  IO.println s!"{entries}"
  let mut tasks := #[]
  let mut seed : UInt64 := 20261224
  for _ in [0:60] do
    seed := next seed
    let mine := seed
    tasks := tasks.push (Task.spawn fun _ => (life.run (mine, #[])).2.2)
  for task in tasks do
    for text in task.get do IO.println text
  IO.println "7"

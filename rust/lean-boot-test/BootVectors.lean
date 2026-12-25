-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.BootOrder
import LeanBoot.Spec.Clock
import LeanBoot.Spec.LoadOption

/-!
Prints questions for the small cores that the boot manager and the clock use, made from a fixed seed,
with the specification's answers, as decimal numbers: what to try in turn, what load options say, and
dates. `src/boot.rs` reads them.
-/

open LeanBoot

/-- The next number of a fixed sequence. -/
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- Random numbers. -/
abbrev Make := StateT UInt64 IO

/-- A number below `bound`. -/
def below (bound : Nat) : Make Nat := do
  modify next
  return ((← get) >>> 33).toNat % bound

/-- Prints numbers. -/
def print (values : List Nat) : Make Unit := IO.println (" ".intercalate (values.map toString))

/-- So many random bytes. -/
def someBytes (length : Nat) : Make (Array UInt8) := do
  let mut bytes := #[]
  for _ in [0:length] do bytes := bytes.push (← below 256).toUInt8
  return bytes

/-- An array as the specifications take it. -/
def given_ (bytes : Array UInt8) : Bytes := ⟨bytes.size, fun i => bytes[i]?.getD 0⟩

/-- An array as numbers. -/
def numbers (bytes : Array UInt8) : List Nat := bytes.size :: bytes.toList.map (·.toNat)

/-- One boot: the settings, and every thing to try. -/
def boot : Make Unit := do
  let next ← someBytes #[0, 2, 2, 1, 3][← below 5]!
  let order ← someBytes (← below 20)
  let disks := #[0, 1, 4, 9, 64][← below 5]!
  let count := order.size / 2 + 6
  let answers := (List.range count ++ [2 ^ 32 + 8, 2 ^ 64 - 1]).flatMap fun i =>
    match Spec.BootOrder.attempt (given_ next) (given_ order) disks i with
      | none => [i, 0, 0]
      | some (.option n) => [i, 1, n]
      | some (.fallback k) => [i, 2, k]
  print (1 :: numbers next ++ numbers order ++ [disks, count + 2] ++ answers)

/-- A node of a device path. -/
def node (kind : UInt8) (length : Nat) : Make (Array UInt8) := do
  let size := length + 4
  return #[kind, 1, size.toUInt8, (size / 256).toUInt8] ++ (← someBytes length)

/-- A load option. One in three is damaged. -/
def option : Make Unit := do
  let mut text := #[]
  for _ in [0:← below 9] do text := text ++ #[(65 + (← below 26)).toUInt8, 0]
  let mut paths := #[]
  for _ in [0:← below 4] do paths := paths ++ (← node 4 (← below 40))
  paths := paths ++ #[0x7f, 0xff, 4, 0]
  if (← below 3) = 0 then paths := paths ++ (← node 1 8) ++ #[0x7f, 0xff, 4, 0]
  let attributes := #[1, 1, 1, 9, 0, 8, 0x101][← below 7]!
  let mut b := #[attributes % 256, attributes / 256, 0, 0, paths.size % 256, paths.size / 256].map Nat.toUInt8
  b := b ++ text ++ #[0, 0] ++ paths ++ (← someBytes (← below 12))
  match ← below 6 with
  | 0 => b := b.extract 0 (← below (b.size + 1))
  | 1 => b := b.set! (← below b.size) (#[0, 1, 4, 0x7f, 0xff][← below 5]!)
  | _ => pure ()
  let answer := match Spec.LoadOption.read (given_ b) with
    | .starts path options => [0, path.start, path.length, options.start, options.length]
    | .damaged => [1, 0, 0, 0, 0]
    | .off => [2, 0, 0, 0, 0]
  print (2 :: numbers b ++ answer)

/-- A date as numbers. -/
def parts (d : Spec.Clock.Date) : List Nat := [d.year, d.month, d.day, d.hour, d.minute, d.second]

/-- The date of a moment. -/
def moment (seconds : Nat) : Make Unit := print (3 :: seconds :: parts (Spec.Clock.date seconds))

/-- A date that may not exist. -/
def date : Make Unit := do
  let year := #[1970, 1969, 2000, 2024, 2025, 2100, 2105, 2106, 0, 65535][← below 10]!
  let d : Spec.Clock.Date := ⟨year, (← below 12) + (← below 3), (← below 5) * 7 + (← below 5),
    (← below 25), (← below 61), (← below 61)⟩
  print (4 :: parts d ++ match Spec.Clock.count d with
    | some seconds => [0, seconds]
    | none => [1, 0])

/-- Every question. -/
def questions : Make Unit := do
  for _ in [0:300] do boot
  for _ in [0:900] do option
  for day in [0:1600] do moment (day * 31 * 86400 + (← below 86400))
  for year in [0:136] do
    for day in [58, 59, 60, 364, 365] do moment ((year * 1461 / 4 + day) * 86400)
  moment (2 ^ 32 - 1)
  for _ in [0:900] do date

/-- Prints them. -/
def main : IO Unit := do
  discard <| questions.run 20261225
  IO.println "5"

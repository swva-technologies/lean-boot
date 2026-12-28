-- SPDX-License-Identifier: MIT
import LeanBoot.Devices.Spec

/-!
Prints questions about what devices and terminals say, made from a fixed seed, with the
specification's answers, as decimal numbers. `src/devices.rs` reads them.
-/

open LeanBoot.Spec.Devices

/-- The next number of a fixed sequence. -/
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- Random numbers. -/
abbrev Make := StateM UInt64

/-- A number below `bound`. -/
def below (bound : Nat) : Make Nat := do
  modify next
  return ((← get) >>> 24).toNat % bound

/-- A number that is one of these, or close to it. -/
def near (values : Array Nat) : Make UInt64 := do
  let value := values[← below values.size]!
  return match ← below 8 with
    | 0 => (value + 1).toUInt64
    | 1 => (value + 2 ^ 64 - 1).toUInt64
    | _ => value.toUInt64

/-- Any number, more often a small one or one with few zeros. -/
def any : Make UInt64 := do
  let bits ← below 65
  let value := next (← get)
  return if (← below 6) = 0 then 0 - 1 else value >>> bits.toUInt64

/-- A question of each sort. -/
def questions : Make (List Ask) := do
  let sizes := #[0, 512, 4096, 1024]
  let addresses := #[0, 4096, 2 ^ 30, 2 ^ 30 + 4096, 2 ^ 30 + 2 ^ 16, 2 ^ 63, 2 ^ 64 - 4096]
  let lengths := #[0, 1, 4096, 2 ^ 16, 2 ^ 64 - 1, 2 ^ 63]
  let frames := #[0, 65536, 131072, 2 ^ 30, 2 ^ 30 + 4096, 2 ^ 64 - 65536]
  let known := (← any) ||| 0x100000040
  let size ← near sizes
  let blocks ← near #[1, 100, 2 ^ 52]
  let end_ ← near #[blocks.toNat]
  let state ← below 240
  return [
    .kind (← near #[2, 4]) (← near (Array.replicate 9 0x74726976)) (← near (Array.replicate 9 2)),
    .features (← near #[2, 3]) (← any),
    .features 2 known,
    .blockSize (← any) (← near sizes),
    .blockSize known (← near sizes),
    .blocks size (← near #[0, 8, 2 ^ 55, 2 ^ 21]),
    .largest size (← any) (← near lengths) (← near lengths),
    .refusal blocks 4096 (← near #[0, 1, blocks.toNat]) (← near #[4096, 8192, 0]),
    .refusal blocks 512 (end_ - 1) (← near #[512, 1024]),
    .refusal (← any) size (← any) (← any),
    .sector size (← any) (← any),
    .piece (← any) (← any),
    .whole (← near #[1, 513]) (← near #[1, 513]) (← near #[0, 1]),
    .whole 513 513 (← near #[0]),
    .inside (← near addresses) (← near lengths) (← near addresses) (← near lengths),
    .pageFrom (← near addresses),
    .beside (← near addresses) (← near lengths) (← near addresses) (← near lengths),
    .key (← any) (← any),
    .key (← below 5).toUInt64 (← below 160).toUInt64,
    .key state.toUInt64 (← below 160).toUInt64,
    .quiet (← below 4).toUInt64,
    .framed (← near frames) (← near frames),
    .framed ((← any) <<< 16) ((← any) <<< 16)]

/-- A question as its numbers. -/
def numbers : Ask → List UInt64
  | .kind a b c => [1, a, b, c, 0]
  | .features a b => [2, a, b, 0, 0]
  | .blockSize a b => [3, a, b, 0, 0]
  | .blocks a b => [4, a, b, 0, 0]
  | .largest a b c d => [5, a, b, c, d]
  | .refusal a b c d => [6, a, b, c, d]
  | .sector a b c => [7, a, b, c, 0]
  | .piece a b => [8, a, b, 0, 0]
  | .whole a b c => [9, a, b, c, 0]
  | .inside a b c d => [10, a, b, c, d]
  | .pageFrom a => [11, a, 0, 0, 0]
  | .beside a b c d => [12, a, b, c, d]
  | .key a b => [13, a, b, 0, 0]
  | .quiet a => [14, a, 0, 0, 0]
  | .framed a b => [15, a, b, 0, 0]

/-- Prints the questions, each with its answer. -/
def main : IO Unit := do
  let mut seed : UInt64 := 20261225
  for _ in [0:600] do
    let (asked, seed') := questions.run seed
    seed := seed'
    for ask in asked do
      IO.println (" ".intercalate ((numbers ask).map toString ++ [toString ask.answer]))
  IO.println "0"

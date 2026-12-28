-- SPDX-License-Identifier: MIT
import LeanBoot.SignedList.Spec

/-!
Prints files with signed lists, whole and damaged, the lowest number that counts, and whether the specification
finds that what surrounds the list is right, as decimal numbers. `src/checks.rs` reads them.
-/

open LeanBoot LeanBoot.Spec.SignedList

/-- A file of `size` bytes: some background, and then numbers of 32 bits at some places. -/
def fileOf (size : Nat) (numbers : List (Nat × Nat)) : Bytes where
  size
  byte i := if size ≤ i then 0 else
    match numbers.reverse.find? fun (at_, _) => at_ ≤ i ∧ i < at_ + 4 with
    | some (at_, number) => .ofNat (number >>> (8 * (i - at_)))
    | none => .ofNat (37 * i + 11)

/-- What surrounds a list, for a file with this number. -/
def frame (number : Nat) : List (Nat × Nat) :=
  [(7856, 0x656c0000), (7860, 0x622d6e61), (7864, 0x20746f6f), (7868, 0x7473696c), (7872, number % 2 ^ 32),
    (7876, number / 2 ^ 32)]

/-- Prints a line: the file as its size, how many numbers are in it and each with its place, then the lowest number,
and 1 if the file is right. -/
def show_ (size : Nat) (numbers : List (Nat × Nat)) (lowest : Nat) : IO Unit :=
  let answer := if fits lowest (fileOf size numbers) then 1 else 0
  IO.println (" ".intercalate ((size :: numbers.length :: numbers.flatMap fun (at_, number) => [at_, number]) ++
    [lowest, answer] |>.map toString))

/-- Prints the lines. The line after the last says 999. -/
def main : IO Unit := do
  let numbers := [0, 1, 5, 255, 256, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 7, 2 ^ 63, 2 ^ 64 - 1]
  for number in numbers do
    for lowest in numbers do
      show_ 7956 (frame number) lowest
  for size in [0, 1, 32, 7855, 7856, 7857, 7864, 7872, 7879, 7880, 7881, 7908, 9000, 16383, 16384, 16385, 16999] do
    show_ size (frame 5) 5
    show_ size (frame 5) 6
  -- Another mark.
  for k in List.range 4 do
    for bit in List.range 32 do
      show_ 7956 ((frame 5).modify k fun (at_, number) => (at_, number ^^^ 2 ^ bit)) 5
  IO.println "999"

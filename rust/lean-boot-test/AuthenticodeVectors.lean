-- SPDX-License-Identifier: MIT
import LeanBoot.Authenticode.Spec

/-!
Prints files with every kind of header, and where the specification divides them, as decimal
numbers. `src/checks.rs` reads them.
-/

open LeanBoot LeanBoot.Spec.Authenticode

/-- A file of `size` bytes: some background, and then numbers of 32 bits at some places. -/
def fileOf (size : Nat) (numbers : List (Nat × Nat)) : Bytes where
  size
  byte i := if size ≤ i then 0 else
    match numbers.reverse.find? fun (at_, _) => at_ ≤ i ∧ i < at_ + 4 with
    | some (at_, number) => .ofNat (number >>> (8 * (i - at_)))
    | none => .ofNat (37 * i + 11)

/-- Prints a file: its size, how many numbers are in it, each with its place, and what follows them. -/
def show_ (size : Nat) (numbers : List (Nat × Nat)) (answer : List Nat) : IO Unit :=
  IO.println (" ".intercalate
    ((size :: numbers.length :: numbers.flatMap fun (at_, number) => [at_, number]) ++ answer |>.map toString))

/-- Prints a line for each file. The answer is 0, or 1 and the places. The line after the last says 999. -/
def main : IO Unit := do
  for header in [0, 64, 100, 170] do
    for size in [135, 136, 137, 175, 176, 177, 250].map (header + ·) ++ [61, 512] do
      for (kind, many) in [(0x20b, 0), (0x20b, 4), (0x20b, 5), (0x20b, 16), (0x20b, 0xffffffff), (0x10b, 16),
          (0x20c, 16)] do
        for start in [0, header + 175, header + 176, header + 180, size - 1, size, 0xffffffff] do
          for length in [0, 1, size - start, size - start + 1, 2 ^ 32 + size - start] do
            let numbers := [(0x3c, header), (header + 24, 0xabcd0000 + kind), (header + 132, many),
              (header + 168, start), (header + 172, length % 2 ^ 32)]
            -- With 4 entries or fewer, only one of each place and length is of use.
            if 4 < many ∨ length = 1 then
              show_ size numbers (match places (fileOf size numbers) with
                | none => [0]
                | some p => [1, p.checksum, p.entry, p.rest, p.stop])
  for header in [200, 376, 377, 0xffffff00, 0xffffffff] do
    show_ 512 [(0x3c, header)] (match places (fileOf 512 [(0x3c, header)]) with
      | none => [0]
      | some p => [1, p.checksum, p.entry, p.rest, p.stop])
  IO.println "999"

-- SPDX-License-Identifier: MIT
import LeanBoot.HashList.Spec

/-!
Prints lists of hashes, whole and damaged, a hash to look for in each, and whether the specification
finds it, as decimal numbers. `src/checks.rs` reads them.
-/

open LeanBoot LeanBoot.Spec.HashList

/-- A list of `size` bytes: some background, and then numbers of 32 bits at some places. -/
def listOf (size : Nat) (numbers : List (Nat × Nat)) : Bytes where
  size
  byte i := if size ≤ i then 0 else
    match numbers.reverse.find? fun (at_, _) => at_ ≤ i ∧ i < at_ + 4 with
    | some (at_, number) => .ofNat (number >>> (8 * (i - at_)))
    | none => .ofNat (37 * i + 11)

/-- The header of a list that says it has `size` bytes. -/
def header (size : Nat) : List (Nat × Nat) :=
  [(0, 0xc1c41626), (4, 0x4092504c), (8, 0xf941a9ac), (12, 0x28439336), (16, size), (20, 0), (24, 48)]

/-- Prints a line: the list as its size, how many numbers are in it and each with its place, then the hash, and 1
if the list has it. -/
def show_ (size : Nat) (numbers : List (Nat × Nat)) (hash : List UInt8) : IO Unit :=
  let answer := if allows (listOf size numbers) hash then 1 else 0
  IO.println (" ".intercalate ((size :: numbers.length :: numbers.flatMap fun (at_, number) => [at_, number]) ++
    hash.map (·.toNat) ++ [answer] |>.map toString))

/-- A hash with another byte at a place. -/
def damaged (hash : List UInt8) (i : Nat) : List UInt8 := hash.modify i (· ^^^ 16)

/-- Prints the lines. The line after the last says 999. -/
def main : IO Unit := do
  for count in [0, 1, 2, 3, 10] do
    let size := 28 + 48 * count
    let list := listOf size (header size)
    for i in List.range (count + 1) do
      -- Hash `i`, or the place after the last one.
      let hash := list.slice (28 + 48 * i + 16) 32
      show_ size (header size) hash
      for j in List.range 32 do
        show_ size (header size) (damaged hash j)
      -- Bytes that are in the list, but not as a hash.
      for at_ in [0, 8, 15, 17, 32] do
        show_ size (header size) (list.slice (28 + 48 * i + at_) 32)
      -- Damaged headers.
      for k in List.range 7 do
        for change in [1, 256, 65536, 2 ^ 24, 2 ^ 32 - 1] do
          show_ size ((header size).modify k fun (at_, number) => (at_, (number + change) % 2 ^ 32)) hash
      -- Lists of another size, which the header may say or not.
      for other in [size - 48, size - 1, size + 1, size + 16, size + 47, size + 48] do
        show_ other (header size) hash
        show_ other (header other) hash
        show_ size (header other) hash
  for size in List.range 28 do
    show_ size (header size) (List.replicate 32 0)
  IO.println "999"

-- SPDX-License-Identifier: MIT
import LeanBoot.Sha256.Spec

/-!
Prints a message of each length up to four blocks, and the specification's hash of it, as decimal
numbers. `src/hashes.rs` reads them.
-/

open LeanBoot.Spec.Sha256

/-- Byte `i` of the message of `length` bytes. -/
def byteAt (length i : Nat) : UInt8 := UInt8.ofNat ((i * i + 7) * (length + 3) * 40503 / 64)

/-- Prints a line for each message: its length, its bytes and its hash. The line after the last says 999. -/
def main : IO Unit := do
  for length in List.range 257 do
    let message := (List.range length).map (byteAt length)
    let hash := digest message
    IO.println (" ".intercalate ((length :: (message ++ hash.bytes).map (·.toNat)).map toString))
  IO.println "999"

-- SPDX-License-Identifier: MIT
import LeanBoot.SlhDsa.Spec

/-!
Prints changes to a signature, and whether the specification still finds it right, as decimal numbers.
`src/signatures.rs` reads them. The file that is named has a key, a signature and a message.
-/

open LeanBoot.Spec.SlhDsa

/-- The bytes of a key. -/
def keySize := 32

/-- Where the message starts. -/
def start := keySize + 7856

/-- Prints a line: a place, what is changed there, how many bytes are left of the file, and 1 if the signature
is right. A change of 0 changes nothing. -/
def show_ (file : List UInt8) (at_ change size : Nat) : IO Unit := do
  let bytes := (file.modify at_ (· ^^^ .ofNat change)).take size
  let key := bytes.take keySize
  let answer := verify key ((bytes.drop keySize).take 7856) (bytes.drop start)
  IO.println s!"{at_} {change} {size} {if answer then 1 else 0}"

/-- Prints the lines. The line after the last says 99999. -/
def main (names : List String) : IO Unit := do
  let [name] := names | throw (.userError "name the file")
  let file := (← IO.FS.readBinFile name).toList
  let all := file.length
  show_ file 0 0 all
  -- A part of the signature, and a byte in it: the first part, a secret of the first tree and its path, the last
  -- path, a chain and the path of the lowest layer, and the last path of the highest.
  for (part, i) in [(0, 0), (1, 3), (13, 15), (182, 0), (183, 7), (218, 1), (490, 15)] do
    show_ file (keySize + 16 * part + i) 1 all
  -- The seed and the root, the message, and one that is cut off.
  for at_ in [0, 31, start, all - 1] do
    show_ file at_ 128 all
  show_ file 0 0 (all - 1)
  -- No room for the signature.
  for size in [start - 1, keySize + 1, keySize] do
    show_ file 0 0 size
  IO.println "99999"

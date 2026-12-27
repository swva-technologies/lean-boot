-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# What is hashed of a program

A program's hash is the one that Microsoft's "Windows Authenticode Portable Executable Signature
Format" names, so that the tools of the distributions compute the same. It covers the file without its checksum,
without the entry of the header that says where the signatures are, and without the signatures, which end the file.

That document goes through the sections one by one, in the order of their places in the file. If they follow
each other without a gap, as in all programs that were tried, that is the rule here. In a file with a gap it leaves the
gap out, and here the gap is hashed too. Such a file has another hash here than the tools say, and no byte of it is
left unnoticed.

The loader gets the same bytes: the file up to the signatures, with zeros in the two other places.
-/

namespace LeanBoot.Spec.Authenticode

open LeanBoot.SecureBoot (Checked)

/-- The places that divide a file. What is hashed is the bytes up to `checksum`, those from 4 bytes later up
to `entry`, and those from `rest` up to `stop`. -/
structure Places where
  /-- Where the checksum is, 4 bytes. -/
  checksum : Nat
  /-- Where the entry for the signatures is. -/
  entry : Nat
  /-- Where it ends. Without one, both are the end of the file. -/
  rest : Nat
  /-- Where the signatures start, or the end of the file. -/
  stop : Nat
  deriving DecidableEq, Repr

/-- The places of a file, or nothing if it is too short, is not of the kind PE32+, or has signatures that do not
end the file. -/
def places (file : Bytes) : Option Places :=
  let header := file.little 0x3c 4
  if file.size < header + 136 ∨ file.little (header + 24) 2 ≠ 0x20b then none
  else if file.little (header + 132) 4 ≤ 4 then some ⟨header + 88, file.size, file.size, file.size⟩
  else if file.size < header + 176 then none
  else
    let start := file.little (header + 168) 4
    let length := file.little (header + 172) 4
    if length = 0 then some ⟨header + 88, header + 168, header + 176, file.size⟩
    else if header + 176 ≤ start ∧ start + length = file.size then
      some ⟨header + 88, header + 168, header + 176, start⟩
    else none

/-- The message that is hashed. -/
def message (file : Bytes) (p : Places) : List UInt8 :=
  file.slice 0 p.checksum ++ file.slice (p.checksum + 4) (p.entry - (p.checksum + 4)) ++
    file.slice p.rest (p.stop - p.rest)

/-- What the loader gets. -/
def kept (file : Bytes) (p : Places) : Bytes where
  size := p.stop
  byte i := if i < p.checksum ∨ (p.checksum + 4 ≤ i ∧ i < p.entry) ∨ (p.rest ≤ i ∧ i < p.stop) then
    file.byte i else 0

/-- What is made of a file. -/
def check (file : Bytes) : Option Checked := (places file).map fun p => ⟨message file p, kept file p⟩

end LeanBoot.Spec.Authenticode

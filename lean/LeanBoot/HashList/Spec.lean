-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# Which hashes are allowed

A list of hashes is a signature list of UEFI (UEFI 2.11, section 32.4.1) with the type
`EFI_CERT_SHA256_GUID`. That is also how the variable `db` shows it to programs. A header of 28 bytes
has the type, the size of the list, the size of a further header, which this type does not have, and the size of an
entry. An entry is the GUID of whoever put it there, and the hash. The GUID means nothing here.

Bytes that are not in this format are a list with no hash in it.
-/

namespace LeanBoot.Spec.HashList

/-- Whether bytes are a list. -/
def good (list : Bytes) : Bool :=
  list.little 0 8 = 0x4092504cc1c41626 ∧ list.little 8 8 = 0x28439336f941a9ac ∧
    list.little 16 4 = list.size ∧ list.little 20 4 = 0 ∧ list.little 24 4 = 48 ∧ list.size % 48 = 28

/-- Hash `i` of a list. -/
def entry (list : Bytes) (i : Nat) : List UInt8 := list.slice (28 + 48 * i + 16) 32

/-- The hashes of a list. -/
def hashes (list : Bytes) : List (List UInt8) :=
  if good list then (List.range (list.size / 48)).map (entry list) else []

/-- Whether a list has a hash. -/
def allows (list : Bytes) (hash : List UInt8) : Bool := hash ∈ hashes list

end LeanBoot.Spec.HashList

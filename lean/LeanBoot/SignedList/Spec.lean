-- SPDX-License-Identifier: MIT
import LeanBoot.HashList.Spec
import LeanBoot.SlhDsa.Spec

/-!
# The signed list

A file on a disk of the guest can allow more programs than the image does. It begins with a signature of
7,856 bytes. What follows is the message that is signed: two zeros, by which FIPS 205 says that the message is
signed as it is and without a context, the 14 letters `lean-boot list`, a number of 8 bytes, and then a list
of hashes as in the image.

The image states the lowest number that it takes. A file has at most 16,384 bytes, so that the work with one
has a limit.
-/

namespace LeanBoot.Spec.SignedList

/-- Whether what surrounds the list is right, but for the signature. -/
def fits (lowest : Nat) (file : Bytes) : Bool :=
  7880 ≤ file.size ∧ file.size ≤ 16384 ∧ file.little 7856 8 = 0x622d6e61656c0000 ∧
    file.little 7864 8 = 0x7473696c20746f6f ∧ lowest ≤ file.little 7872 8

/-- Whether the signature is right for all that follows it. -/
def signed (key : List UInt8) (file : Bytes) : Bool :=
  SlhDsa.verify key (file.slice 0 7856) (file.slice 7856 (file.size - 7856))

/-- Whether a program with this hash may start. -/
def allows (image : Bytes) (key : List UInt8) (lowest : Nat) (file : Option Bytes) (hash : List UInt8) : Bool :=
  HashList.allows image hash || file.any fun file =>
    fits lowest file && signed key file && HashList.allows (SecureBoot.rest file) hash

end LeanBoot.Spec.SignedList

-- SPDX-License-Identifier: MIT
import LeanBoot.HashList.Impl

/-!
# The signed list: the code that runs

Word 0 is the lowest number that is taken. The answer is word 0 too: 1 if what surrounds the list is right, and
else 0. The signature is for the core that checks signatures.
-/

namespace LeanBoot.Core.SignedList

variable {n w : UInt64}

open Mem (word put)
open HashList (long)

/-- Whether what surrounds the list is right. -/
@[inline] def good (t : @& Input n) (lowest : UInt64) : Bool :=
  7880 ≤ n ∧ n ≤ 16384 ∧ long t 7856 = 0x622d6e61656c0000 ∧ long t 7864 = 0x7473696c20746f6f ∧
    lowest ≤ long t 7872

/-- Looks at it. -/
def fits (t : @& Input n) (m : Mem w) : Mem w := if good t (word m 0) then put m 0 1 else put m 0 0

/-- Says whether what surrounds the list in `n` bytes is right for the lowest number in word 0. -/
@[export lean_boot_signed_list_fits]
def fitsCall (n w : UInt64) (t : Input n) (m : Mem w) : Mem w := Mem.after t (fits t m)

end LeanBoot.Core.SignedList

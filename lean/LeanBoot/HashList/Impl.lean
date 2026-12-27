-- SPDX-License-Identifier: MIT
import LeanBoot.Text.Impl

/-!
# Which hashes are allowed: the code that runs

Words 0 to 3 are the hash, as SHA-256 leaves it in them, 8 bytes in each and the first in the lowest place. The
answer is word 4: 1 if the list has the hash, and else 0.
-/

namespace LeanBoot.Core.HashList

variable {n w : UInt64}

open Mem (word put)

/-- The little-endian number of 64 bits at `i`. -/
@[inline] def long (t : @& Input n) (i : UInt64) : UInt64 := t.word i + t.word (i + 4) * 4294967296

/-- Whether the hash at `at_` is the one in the words. -/
@[inline] def same (t : @& Input n) (at_ : UInt64) (m : @& Mem w) : Bool :=
  long t at_ == word m 0 && long t (at_ + 8) == word m 1 && long t (at_ + 16) == word m 2 &&
    long t (at_ + 24) == word m 3

/-- Whether the header is that of a list. -/
@[inline] def good (t : @& Input n) : Bool :=
  long t 0 = 0x4092504cc1c41626 ∧ long t 8 = 0x28439336f941a9ac ∧ t.word 16 = n ∧ t.word 20 = 0 ∧
    t.word 24 = 48 ∧ n % 48 = 28

/-- Looks for the hash among so many. -/
@[inline] def search (t : @& Input n) (count : UInt64) (m : Mem w) : Mem w :=
  loop count 0 m fun i m => if same t (44 + 48 * i) m then .stop (put m 4 1) else .again (i + 1) m

/-- Looks for the hash. -/
def allows (t : @& Input n) (m : Mem w) : Mem w :=
  let m := put m 4 0
  if good t then search t (n / 48) m else m

/-- Says whether the list in `n` bytes has the hash that the words hold. -/
@[export lean_boot_hashes_allow]
def allowCall (n w : UInt64) (t : Input n) (m : Mem w) : Mem w := Mem.after t (allows t m)

end LeanBoot.Core.HashList

-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Text

/-!
# CRC-32: the code that runs

Word 0 holds the checksum of the bytes so far, 0 at the start. A call goes on with the bytes it
is given. `LeanBoot.Refinement.Crc32` proves that this answers what `LeanBoot.Spec.Crc32` says.

It works bit by bit, with no table. The checksums it is for are those of partition tables,
16 KiB as a rule.
-/

namespace LeanBoot.Core.Crc32

variable {n w : UInt64}

open Mem (word put)

/-- The step for one bit. -/
@[inline] def bit (c : UInt64) : UInt64 :=
  if c &&& 1 = 1 then (c >>> 1) ^^^ 0xedb88320 else c >>> 1

/-- The steps for one byte. -/
def step (c b : UInt64) : UInt64 := bit (bit (bit (bit (bit (bit (bit (bit (c ^^^ b))))))))

/-- Goes on with every byte of the input. -/
def update (t : @& Input n) (m : Mem w) : Mem w :=
  let m := loop n 0 (put m 0 ((word m 0 &&& 0xffffffff) ^^^ 0xffffffff)) fun i m =>
    .again (i + 1) (put m 0 (step (word m 0) (t.at i)))
  put m 0 (word m 0 ^^^ 0xffffffff)

/-- Goes on with the checksum in word 0 for `n` more bytes. -/
@[export lean_boot_crc32_update]
def updateCall (n w : UInt64) (t : Input n) (m : Mem w) : Mem w := Mem.after t (update t m)

end LeanBoot.Core.Crc32

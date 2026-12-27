-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# CRC-32: what the core must answer

`LeanBoot.Partition.crc32` is the checksum of a whole list of bytes. The core takes them a
piece at a time, so its question is how the checksum of some bytes goes on with more of them.
-/

namespace LeanBoot.Spec.Crc32

open LeanBoot.Partition (crcBit crc32)

/-- The eight steps for one byte. -/
def step (c : UInt32) (b : UInt8) : UInt32 :=
  crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (c ^^^ b.toUInt32))))))))

/-- The checksum of some bytes and then of these, from that of the first ones. -/
def goOn (before : UInt32) (bytes : List UInt8) : UInt32 := ~~~ bytes.foldl step (~~~ before)

end LeanBoot.Spec.Crc32

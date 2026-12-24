-- SPDX-License-Identifier: MIT
import LeanBoot

/-!
# Small checks of the definitions the promises use

A promise is only as good as the definitions it is written in. These run them on
values known from elsewhere. The build fails if one is wrong.
-/

namespace LeanBootAudit

open LeanBoot

/-- A list as bytes. -/
def bytesOf (l : List UInt8) : Bytes := ⟨l.length, fun i => l[i]?.getD 0⟩

-- The published check value of CRC-32, and the checksum of nothing.
#guard Partition.crc32 "123456789".toUTF8.toList = 0xcbf43926
#guard Partition.crc32 [] = 0

-- Both byte orders.
#guard (bytesOf [0x12, 0x34, 0x56, 0x78]).little 0 4 = 0x78563412
#guard (bytesOf [0x12, 0x34, 0x56, 0x78]).big 0 4 = 0x12345678

-- The GPT signature is the text `EFI PART`.
#guard (bytesOf "EFI PART".toUTF8.toList).little 0 8 = 0x5452415020494645

-- A device tree of 0x48 bytes states that at offset 4.
#guard DeviceTree.statedSize (bytesOf [0xd0, 0x0d, 0xfe, 0xed, 0, 0, 0, 0x48]) = 0x48

/-- A GPT header block of 512 bytes with one 128-byte entry, both checksums made by
Python's `zlib.crc32`. -/
def sampleHeader : Bytes := bytesOf <|
  "EFI PART".toUTF8.toList ++ [0, 0, 1, 0, 92, 0, 0, 0] ++ [57, 236, 51, 63] ++ [0, 0, 0, 0] ++
    [1, 0, 0, 0, 0, 0, 0, 0] ++ [99, 0, 0, 0, 0, 0, 0, 0] ++ [34, 0, 0, 0, 0, 0, 0, 0] ++
    [66, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 16 7 ++ [2, 0, 0, 0, 0, 0, 0, 0] ++
    [1, 0, 0, 0] ++ [128, 0, 0, 0] ++ [15, 152, 250, 229] ++ List.replicate 420 0

/-- The sample's one entry. -/
def sampleEntries : Bytes := bytesOf (List.replicate 128 9)

/-- The sample as a copy of a GPT. -/
def sample : Partition.GptCopy := ⟨sampleHeader, sampleEntries⟩

-- The two checksums cover what the definitions say they cover.
#guard sampleHeader.size = 512
#guard (Partition.crc32 sample.checksummed).toNat = sampleHeader.little 16 4
#guard (Partition.crc32 (sampleEntries.slice 0 sampleEntries.size)).toNat = sampleHeader.little 88 4

-- `BootNext` comes first, then `BootOrder`, then the fallback on each disk.
#guard (BootOrder.Settings.mk (some 7) [3, 1] 2).attempts =
  [.option 7, .option 3, .option 1, .fallback 0, .fallback 1]

/-- A volume whose cluster 2 leads to 3 and 3 back to 2. -/
def circle : Fat.Volume := ⟨100, 2, 512, fun c => if c = 2 then 3 else 2, fun _ => false, fun _ _ => 0⟩

-- A circle has chains of any length, so nothing in the disk itself stops a walk.
example : circle.Chain 2 [2, 3, 2, 3] :=
  .next ⟨by decide, by decide⟩ (.next ⟨by decide, by decide⟩
    (.next ⟨by decide, by decide⟩ (.one ⟨by decide, by decide⟩)))

end LeanBootAudit

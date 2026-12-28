-- SPDX-License-Identifier: MIT

/-!
# What devices say: the code that runs

Each function works on words alone: it has no memory and no loop.
`LeanBoot.Devices.Refinement` proves that each answers what `LeanBoot.Devices.Spec` says.
-/

namespace LeanBoot.Core.Devices

/-! ## Finding a device -/

/-- The kind of device behind some registers, or 0. -/
@[export lean_boot_device_kind]
def kind (id magic version : UInt64) : UInt64 :=
  if magic = 0x74726976 ∧ version = 2 ∧ 2 ≤ id ∧ id ≤ 4 then id else 0

/-- The features to take, or 0. -/
@[export lean_boot_device_features]
def features (kind offered : UInt64) : UInt64 :=
  if offered / 4294967296 % 2 = 1 then
    offered &&& (12884901888 + if kind = 2 then 610 else 0)
  else 0

/-! ## Disks -/

/-- The size of the blocks, or 0. -/
@[export lean_boot_disk_block_size]
def blockSize (features stated : UInt64) : UInt64 :=
  if features / 64 % 2 = 0 then 512
  else if stated = 512 ∨ stated = 4096 then stated else 0

/-- How many blocks there are. -/
@[export lean_boot_disk_blocks]
def blocks (size sectors : UInt64) : UInt64 :=
  if sectors < 36028797018963968 ∧ size ≠ 0 then sectors / (size / 512) else 0

/-- The most bytes for one request. -/
@[export lean_boot_disk_largest]
def largest (size features room most : UInt64) : UInt64 :=
  let room := if features / 2 % 2 = 1 ∧ most < room then most else room
  if size = 0 then 0 else room / size * size

/-- Whether a transfer is refused, and why. -/
@[export lean_boot_disk_refusal]
def refusal (blocks size first length : UInt64) : UInt64 :=
  if size = 0 then 1
  else if length % size ≠ 0 then 1
  else if first ≤ blocks ∧ length / size ≤ blocks - first then 0 else 2

/-- The sector where a transfer goes on. -/
@[export lean_boot_disk_sector]
def sector (size first done : UInt64) : UInt64 := first * (size / 512) + done / 512

/-- The bytes of the next request. -/
@[export lean_boot_disk_piece]
def piece (largest left : UInt64) : UInt64 := if largest ≤ left then largest else left

/-- Whether a request did all it was asked for. -/
@[export lean_boot_device_whole]
def whole (writable length status : UInt64) : UInt64 :=
  if length = writable ∧ status = 0 then 1 else 0

/-! ## Memory for a device -/

/-- Whether some bytes are inside a range. -/
@[export lean_boot_area_inside]
def inside (at_ size start length : UInt64) : UInt64 :=
  if start ≤ at_ ∧ at_ - start ≤ length ∧ size ≤ length - (at_ - start) then 1 else 0

/-- The first page boundary from an address on, or 0. -/
@[export lean_boot_area_page_from]
def pageFrom (at_ : UInt64) : UInt64 :=
  if at_ ≤ 18446744073709547520 then (at_ + 4095) / 4096 * 4096 else 0

/-- Where to look on, so that some bytes do not touch a range. -/
@[export lean_boot_area_beside]
def beside (at_ size start length : UInt64) : UInt64 :=
  if (at_ ≤ start ∧ size ≤ start - at_) ∨ (start ≤ at_ ∧ length ≤ at_ - start) then at_
  else if length ≤ 18446744073709551615 - start then pageFrom (start + length) else 0

/-- Whether a pool is one for the disk with the variables. -/
@[export lean_boot_area_framed]
def framed (start length : UInt64) : UInt64 :=
  if start % 65536 = 0 ∧ length % 65536 = 0 ∧ 131072 ≤ length then 1 else 0

/-! ## Keys

A state and a key are one word: the state, the character from bit 16 on, and the scan code from
bit 32 on. The states are numbered as in the specification. -/

/-- The scan code of a key that ends in a letter. -/
def scanOfLetter (byte : UInt64) : UInt64 :=
  if 65 ≤ byte ∧ byte ≤ 68 then byte - 64
  else if byte = 72 then 5 else if byte = 70 then 6
  else if 80 ≤ byte ∧ byte ≤ 83 then byte - 69
  else 0

/-- The scan code of a key that is a number and `~`. -/
def scanOfNumber (n : UInt64) : UInt64 :=
  if n = 1 ∨ n = 7 then 5 else if n = 2 then 7 else if n = 3 then 8
  else if n = 4 ∨ n = 8 then 6 else if n = 5 then 9 else if n = 6 then 10
  else if 11 ≤ n ∧ n ≤ 15 then n else if 17 ≤ n ∧ n ≤ 21 then n - 1
  else if n = 23 ∨ n = 24 then n - 2
  else 0

/-- What a byte means that belongs to no such key. -/
def plain (byte : UInt64) : UInt64 :=
  if byte = 27 then 1
  else if byte = 127 then 524288
  else if byte < 128 then 65536 * byte
  else 0

/-- What the last byte of a key means, or one that no key has there. -/
def last (byte scan : UInt64) : UInt64 :=
  if byte < 32 ∨ 126 < byte then plain byte else 4294967296 * scan

/-- What the last byte means after a number. -/
def lastOf (byte n : UInt64) : UInt64 :=
  last byte (if byte = 126 then scanOfNumber n else scanOfLetter byte)

/-- Takes one byte. -/
@[export lean_boot_key_take]
def key (state byte : UInt64) : UInt64 :=
  if state = 1 then
    if byte = 91 then 2 else if byte = 79 then 3
    else if byte = 27 then 98784247809 else plain byte
  else if state = 3 then last byte (scanOfLetter byte)
  else if state = 2 then
    if 48 ≤ byte ∧ byte ≤ 57 then 16 + (byte - 48)
    else if 32 ≤ byte ∧ byte ≤ 63 then 128
    else last byte (scanOfLetter byte)
  else if 16 ≤ state ∧ state ≤ 115 then
    if 48 ≤ byte ∧ byte ≤ 57 then
      let n := 10 * (state - 16) + (byte - 48)
      16 + if n ≤ 99 then n else 99
    else if 32 ≤ byte ∧ byte ≤ 63 then 128 + (state - 16) else lastOf byte (state - 16)
  else if 128 ≤ state ∧ state ≤ 227 then
    if 32 ≤ byte ∧ byte ≤ 63 then state else lastOf byte (state - 128)
  else plain byte

/-- What it means that no more bytes came. -/
@[export lean_boot_key_quiet]
def quiet (state : UInt64) : UInt64 := if state = 1 then 98784247808 else 0

end LeanBoot.Core.Devices

-- SPDX-License-Identifier: MIT

/-!
# Small blocks of the pool: the code that runs

Which allocator a call is for. It has no loop and no memory of its own.
`LeanBoot.SmallBlocks.Refinement` proves that this answers what `LeanBoot.SmallBlocks.Spec` says.
-/

namespace LeanBoot.Core.SmallBlocks

/-- Whether a block of this many bytes comes from a region: 1 if so, and 0 if the map has it. The
kinds are `EfiReservedMemoryType`, `EfiLoaderData` and `EfiBootServicesData`. -/
@[export lean_boot_blocks_shares]
def sharesCall (kind bytes : UInt64) : UInt64 :=
  if bytes ≤ 4096 then
    if kind = 0 then 1 else if kind = 2 then 1 else if kind = 4 then 1 else 0
  else 0

/-- Where an address is in the region that starts at `base`, or all ones if it is not in it. -/
@[export lean_boot_blocks_offset]
def offsetCall (base address : UInt64) : UInt64 :=
  if base ≤ address then
    let offset := address - base
    if offset < 262144 then offset else 18446744073709551615
  else 18446744073709551615

end LeanBoot.Core.SmallBlocks

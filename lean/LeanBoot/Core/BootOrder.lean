-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Text

/-!
# What to boot: the code that runs

The answer is the number in word 0. Up to 65,535 it is the option `Boot####` with this number. From 2^32 on it
is the fallback program on the disk with the rest, and 2^33 says that nothing is left to try.
-/

namespace LeanBoot.Core.BootOrder

variable {n d w : UInt64}

/-- What to try after `i` things failed. `next` holds the bytes of the variable `BootNext` and `order`
those of `BootOrder`, with none if there is no such variable. -/
def attempt (next : @& Input n) (order : @& Input d) (disks i : UInt64) : UInt64 :=
  let first := if n = 2 then 1 else 0
  if i < first then next.half 0
  else
    let i := i - first
    if i < d / 2 then order.half (2 * i)
    else
      let i := i - d / 2
      if i < disks ∧ i < 4294967296 then 4294967296 + i else 8589934592

/-- Says what to try after `i` things failed. -/
@[export lean_boot_boot_attempt]
def attemptCall (n d w disks i : UInt64) (next : Input n) (order : Input d) (m : Mem w) : Mem w :=
  Mem.after next (Mem.after order (Mem.put m 0 (attempt next order disks i)))

end LeanBoot.Core.BootOrder

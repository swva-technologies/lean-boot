-- SPDX-License-Identifier: MIT
import LeanBoot.Text.Refinement

/-!
# Reading bytes: how large a number can be
-/

namespace LeanBoot.Core

open LeanBoot.Spec.DeviceTree

variable {n : UInt64} (t : Input n)

theorem cell_lt (i : UInt64) (h : i.toNat + 4 ≤ n.toNat) : (t.cell i).toNat < 4294967296 := by
  rw [cell_eq t i h]; exact big4_lt _ _

end LeanBoot.Core

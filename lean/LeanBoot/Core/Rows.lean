-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Memory

/-!
# Rows of four words

Several cores keep a list in the caller's words: from word 32 on, one row of four words after
another. Here are the loads and stores of a row, each with its place shown to be inside.
-/

namespace LeanBoot.Core.Rows

variable {w : UInt64}

/-- How many rows fit. -/
@[inline] def slots (w : UInt64) : UInt64 := (w - 32) / 4

theorem word_inside {i k : UInt64} (room : 32 ≤ w.toNat) (h : i < slots w) (hk : k.toNat < 4) :
    (32 + i * 4 + k).toNat < w.toNat := by
  simp only [slots, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, UInt64.toNat_sub,
    UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h ⊢
  have := w.toNat_lt
  omega

/-- Word `k` of row `i`. -/
@[inline] def part (m : @& Mem w) (i k : UInt64) (h : i < slots w)
    (hk : k.toNat < 4 := by decide) : UInt64 :=
  m.get (32 + i * 4 + k) (word_inside m.room h hk)

/-- Changes word `k` of row `i`. -/
@[inline] def setPart (m : Mem w) (i k v : UInt64) (h : i < slots w)
    (hk : k.toNat < 4 := by decide) : Mem w :=
  m.set (32 + i * 4 + k) v (word_inside m.room h hk)

/-- Writes row `i`. -/
@[inline] def write (m : Mem w) (i a b c d : UInt64) (h : i < slots w) : Mem w :=
  setPart (setPart (setPart (setPart m i 0 a h) i 1 b h) i 2 c h) i 3 d h

end LeanBoot.Core.Rows

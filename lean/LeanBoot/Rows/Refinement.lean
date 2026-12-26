-- SPDX-License-Identifier: MIT
import LeanBoot.Memory.Refinement
import LeanBoot.Rows.Impl

/-!
# Rows of four words: where each word is

What storing one row changes, and that it leaves every other word alone.
-/

namespace LeanBoot.Core.Rows

variable {w : UInt64} {m : Mem w}

/-- How many rows there is room for. -/
def room (w : UInt64) : Nat := (w.toNat - 32) / 4

theorem slots_eq (m : Mem w) : (slots w).toNat = room w := by
  have := m.room
  have := w.toNat_lt
  simp only [slots, room, UInt64.toNat_div, UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  omega

theorem room_lt (w : UInt64) : room w < 2 ^ 62 := by
  have := w.toNat_lt
  unfold room; omega

theorem slot_lt (m : Mem w) (i : UInt64) : i < slots w ↔ i.toNat < room w := by
  rw [UInt64.lt_iff_toNat_lt, slots_eq m]

theorem index_eq (m : Mem w) {i k : UInt64} (h : i < slots w) (hk : k.toNat < 4) :
    (32 + i * 4 + k).toNat = 32 + 4 * i.toNat + k.toNat := by
  rw [slot_lt m] at h
  have := w.toNat_lt
  unfold room at h
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

variable {i a b c d : UInt64} {h : i < slots w}

theorem write_read (j : Nat) : (write m i a b c d h).read j =
    if j = 32 + 4 * i.toNat then a else if j = 32 + 4 * i.toNat + 1 then b
    else if j = 32 + 4 * i.toNat + 2 then c else if j = 32 + 4 * i.toNat + 3 then d
    else m.read j := by
  have e0 := index_eq m (k := 0) h (by decide)
  have e1 := index_eq m (k := 1) h (by decide)
  have e2 := index_eq m (k := 2) h (by decide)
  have e3 := index_eq m (k := 3) h (by decide)
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero] at e0 e1 e2 e3
  simp only [write, setPart, Mem.read_set, e0, e1, e2, e3]
  repeat' split
  all_goals first | rfl | omega

theorem write_low {j : Nat} (hj : j < 32) :
    (write m i a b c d h).read j = m.read j := by
  rw [write_read, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

@[simp] theorem write_rounds : (write m i a b c d h).rounds = m.rounds := rfl

theorem part_read {k : UInt64} (h : i < slots w) (hk : k.toNat < 4) :
    part m i k h hk = m.read (32 + 4 * i.toNat + k.toNat) := by
  unfold part
  rw [Mem.get_eq, index_eq m h hk]

end LeanBoot.Core.Rows

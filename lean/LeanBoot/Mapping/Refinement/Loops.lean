-- SPDX-License-Identifier: MIT
import LeanBoot.Mapping.Impl
import LeanBoot.Mapping.Spec
import LeanBoot.Rows.Refinement

/-!
# Page mapping: what each loop does to the words

Nothing here knows what the words mean. Each statement says which words a loop changes, to
what, and how many rounds it takes.
-/

namespace LeanBoot.Core.Mapping

open Mem (word put)
open Rows

variable {w : UInt64} {m m' : Mem w}

/-- How many tables fit. -/
def room (w : UInt64) : Nat := if w.toNat < 1536 then 0 else min 248 ((w.toNat - 1536) / 512)

theorem slots_nat : (slots w).toNat = room w := by
  have := w.toNat_lt
  have c : w < 1536 ↔ w.toNat < 1536 := UInt64.lt_iff_toNat_lt
  have d : 1536 ≤ w.toNat → ((w - 1536) / 512).toNat = (w.toNat - 1536) / 512 := fun h => by
    simp only [UInt64.toNat_div, UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    omega
  unfold slots room
  by_cases h : w.toNat < 1536
  · rw [ite_eq_left (c.mpr h), ite_eq_left h]; rfl
  · rw [ite_eq_right (mt c.mp h), ite_eq_right h]
    have d := d (by omega)
    by_cases g : 248 < (w - 1536) / 512
    · rw [ite_eq_left g]
      rw [UInt64.lt_iff_toNat_lt, d] at g
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at g ⊢
      omega
    · rw [ite_eq_right g]
      rw [UInt64.lt_iff_toNat_lt, d] at g
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at g
      omega

theorem slots_lt {t : UInt64} : t < slots w ↔ t.toNat < room w := by
  rw [UInt64.lt_iff_toNat_lt, slots_nat]

theorem room_le (w : UInt64) : room w ≤ 248 := by unfold room; split <;> omega

theorem room_words (w : UInt64) (h : 0 < room w) : 1536 + 512 * room w ≤ w.toNat := by
  unfold room at *
  by_cases c : w.toNat < 1536
  · rw [ite_eq_left c] at h; omega
  · rw [ite_eq_right c]; omega

/-- Entry `i` of table `t`. -/
noncomputable def cellAt (m : Mem w) (t i : Nat) : UInt64 := m.read (1536 + 512 * t + i)

/-- The first page of table `t`, and the pages of each of its entries. -/
noncomputable def rowOf (m : Mem w) (t : Nat) : Nat × Nat :=
  ((m.read (32 + 4 * t)).toNat, (m.read (32 + 4 * t + 1)).toNat)

theorem cell_nat {t i : UInt64} (h : t < slots w) (hi : i < 512) :
    (1536 + t * 512 + i).toNat = 1536 + 512 * t.toNat + i.toNat := by
  have h := slots_lt.mp h
  have := room_le w
  rw [UInt64.lt_iff_toNat_lt] at hi
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod] at *
  omega

theorem cell_eq {t i : UInt64} (h : t < slots w) (hi : i < 512) :
    cell m t i h hi = cellAt m t.toNat i.toNat := by
  unfold cell cellAt; rw [Mem.get_eq, cell_nat h hi]

theorem rootCell_eq {i : UInt64} (h : 0 < slots w) (hi : i < 512) :
    rootCell m i h hi = cellAt m 0 i.toNat := by
  unfold rootCell cellAt
  rw [Mem.get_eq]
  rw [UInt64.lt_iff_toNat_lt] at hi
  congr 1
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  omega

theorem setCell_read {t i v : UInt64} (h : t < slots w) (hi : i < 512) (j : Nat) :
    (setCell m t i v h hi).read j = if j = 1536 + 512 * t.toNat + i.toNat then v else m.read j := by
  unfold setCell; rw [Mem.read_set, cell_nat h hi]

theorem row_eq {t : UInt64} (h : t < slots w) :
    ((part m t 0 (row_inside h)).toNat, (part m t 1 (row_inside h)).toNat) = rowOf m t.toNat := by
  simp only [rowOf, part_read, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero]

theorem succ_nat {x : UInt64} {n : Nat} (h : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; omega

/-! ## Searching for a table -/

/-- What a search leaves. -/
structure Sought (m m' : Mem w) (r : Nat × Nat) : Prop where
  /-- Every word but 14 is as it was. -/
  keeps : ∀ j, j ≠ 14 → m'.read j = m.read j
  /-- One round for each table at most. -/
  rounds : m'.rounds ≤ m.rounds + (m.read 2).toNat
  /-- There is none, or here it is. -/
  found : (m'.read 14 = 0 ∧ ∀ t < (m.read 2).toNat, rowOf m t ≠ r) ∨
    ∃ t < (m.read 2).toNat, (m'.read 14).toNat = t + 1 ∧ rowOf m t = r

theorem rowOf_keeps (h : ∀ j, j ≠ 14 → m'.read j = m.read j) (t : Nat) : rowOf m' t = rowOf m t := by
  unfold rowOf; rw [h _ (by omega), h _ (by omega)]

theorem seek_did (fits : (m.read 2).toNat ≤ room w) (first size : UInt64) :
    Sought m (seek m first size) (first.toNat, size.toNat) := by
  have rl := room_le w
  unfold seek
  refine loop_rule (P := fun left t m' => t.toNat + left = (m.read 2).toNat ∧
      (∀ j, j ≠ 14 → m'.read j = m.read j) ∧ m'.read 14 = 0 ∧
      m'.rounds + left = m.rounds + (m.read 2).toNat ∧
      ∀ i < t.toNat, rowOf m i ≠ (first.toNat, size.toNat))
    (Q := fun m' => Sought m m' (first.toNat, size.toNat)) ?_ ?_ ?_
  · rintro left t m' ⟨ht, k, z, r, no⟩
    have c : t < slots w := slots_lt.mpr (by omega)
    have t1 : (t + 1).toNat = t.toNat + 1 := succ_nat (n := 248) (by omega) (by decide)
    have e := (row_eq (m := m'.tick) c).trans (rowOf_keeps (m := m) k _)
    rw [dite_eq_left c]
    by_cases g : (part m'.tick t 0 (row_inside c) == first &&
        part m'.tick t 1 (row_inside c) == size) = true
    · rw [ite_eq_left g]
      simp only [Bool.and_eq_true, beq_iff_eq] at g
      rw [g.1, g.2] at e
      refine ⟨fun j hj => ?_, by simp only [Mem.rounds_put, Mem.rounds_tick]; omega,
        .inr ⟨t.toNat, by omega, ?_, e.symm⟩⟩
      · rw [Mem.read_put]; exact (ite_eq_right hj).trans (k j hj)
      · rw [Mem.read_put]; exact (congrArg UInt64.toNat (ite_eq_left rfl)).trans t1
    · rw [ite_eq_right g]
      refine ⟨by omega, k, z, by simp only [Mem.rounds_tick]; omega, fun i hi => ?_⟩
      by_cases h : i = t.toNat
      · subst h
        rw [← e]
        intro q
        apply g
        simp only [Prod.mk.injEq, UInt64.toNat_inj] at q
        simp [q.1, q.2]
      · exact no i (by omega)
  · rintro t m' ⟨ht, k, z, r, no⟩
    exact ⟨k, by omega, .inl ⟨z, fun i hi => no i (by omega)⟩⟩
  · refine ⟨by simp, fun j hj => ?_, by simp, by simp, by simp⟩
    rw [Mem.read_put]; exact ite_eq_right hj

/-! ## A new table -/

theorem lay_did {t : UInt64} (ht : t.toNat < room w) (first size a : UInt64) :
    (∀ j, (lay m t first size a).read j =
      if 1536 + 512 * t.toNat ≤ j ∧ j < 1536 + 512 * t.toNat + 512 then
        leaf (first + UInt64.ofNat (j - (1536 + 512 * t.toNat)) * size) size a
      else m.read j) ∧
    (lay m t first size a).rounds = m.rounds + 512 := by
  have rl := room_le w
  unfold lay
  refine loop_rule (P := fun left i m' => i.toNat + left = 512 ∧ m'.rounds + left = m.rounds + 512 ∧
      ∀ j, m'.read j =
        if 1536 + 512 * t.toNat ≤ j ∧ j < 1536 + 512 * t.toNat + i.toNat then
          leaf (first + UInt64.ofNat (j - (1536 + 512 * t.toNat)) * size) size a
        else m.read j)
    (Q := fun m' => (∀ j, m'.read j =
        if 1536 + 512 * t.toNat ≤ j ∧ j < 1536 + 512 * t.toNat + 512 then
          leaf (first + UInt64.ofNat (j - (1536 + 512 * t.toNat)) * size) size a
        else m.read j) ∧ m'.rounds = m.rounds + 512) ?_ ?_ ?_
  · rintro left i m' ⟨hi, r, k⟩
    have c : t < slots w ∧ i < 512 := ⟨slots_lt.mpr ht, by rw [UInt64.lt_iff_toNat_lt]; exact (by omega : i.toNat < 512)⟩
    have i1 : (i + 1).toNat = i.toNat + 1 := succ_nat (n := 512) (by omega) (by decide)
    rw [dite_eq_left c]
    refine ⟨by omega, ?_, fun j => ?_⟩
    · show m'.tick.rounds + left = _
      simp only [Mem.rounds_tick]; omega
    · rw [setCell_read, i1]
      by_cases e : j = 1536 + 512 * t.toNat + i.toNat
      · rw [ite_eq_left e, ite_eq_left (by omega), show j - (1536 + 512 * t.toNat) = i.toNat by omega,
          UInt64.ofNat_toNat]
      · rw [ite_eq_right e, Mem.read_tick, k]
        by_cases q : 1536 + 512 * t.toNat ≤ j ∧ j < 1536 + 512 * t.toNat + i.toNat
        · rw [ite_eq_left q, ite_eq_left (by omega)]
        · rw [ite_eq_right q, ite_eq_right (by omega)]
  · rintro i m' ⟨hi, r, k⟩
    rw [show i.toNat = 512 by omega] at k
    exact ⟨k, by omega⟩
  · exact ⟨by decide, rfl, fun j => (ite_eq_right (by simp only [UInt64.toNat_zero]; omega)).symm⟩

/-! ## Ranges of RAM -/

/-- The pages that range `j` of RAM touches. -/
noncomputable def ramOf (m : Mem w) (j : Nat) : Nat × Nat :=
  ((m.read (1024 + 2 * j)).toNat, (m.read (1024 + 2 * j + 1)).toNat)

theorem ram_nat {j : UInt64} (h : j.toNat < 256) : (1024 + j * 2).toNat = 1024 + 2 * j.toNat ∧
    (1024 + j * 2 + 1).toNat = 1024 + 2 * j.toNat + 1 := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

open Spec.Mapping (meet) in
theorem meets_did (hw : 2048 ≤ w.toNat) (fits : (m.read 5).toNat ≤ 256) (first last : UInt64) :
    (∀ j, j ≠ 14 → (meets m first last).read j = m.read j) ∧
    (meets m first last).rounds ≤ m.rounds + 256 ∧
    ((meets m first last).read 14 = 0 ↔
      ∀ j < (m.read 5).toNat, meet (first.toNat, last.toNat) (ramOf m j) = false) := by
  unfold meets
  refine loop_rule (P := fun left j m' => j.toNat + left = (m.read 5).toNat ∧
      m'.rounds + left ≤ m.rounds + (m.read 5).toNat ∧
      (∀ j, j ≠ 14 → m'.read j = m.read j) ∧ m'.read 14 = 0 ∧
      ∀ i < j.toNat, meet (first.toNat, last.toNat) (ramOf m i) = false)
    (Q := fun m' => (∀ j, j ≠ 14 → m'.read j = m.read j) ∧ m'.rounds ≤ m.rounds + 256 ∧
      (m'.read 14 = 0 ↔
        ∀ j < (m.read 5).toNat, meet (first.toNat, last.toNat) (ramOf m j) = false)) ?_ ?_ ?_
  · rintro left j m' ⟨hj, r, k, z, no⟩
    have c : 2048 ≤ w ∧ j < 256 := ⟨UInt64.le_iff_toNat_le.mpr hw,
      UInt64.lt_iff_toNat_lt.mpr (by simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)⟩
    have j1 : (j + 1).toNat = j.toNat + 1 := succ_nat (n := 256) (by omega) (by decide)
    obtain ⟨e1, e2⟩ := ram_nat (j := j) (by omega)
    rw [dite_eq_left c]
    have test : (m'.tick.get (1024 + j * 2) (ram_inside c.1 c.2).2 < last &&
        first < m'.tick.get (1024 + j * 2 + 1) (ram_inside c.1 c.2).1) =
        meet (first.toNat, last.toNat) (ramOf m j.toNat) := by
      rw [Mem.get_eq, Mem.get_eq, e1, e2, Mem.read_tick, Mem.read_tick, k _ (by omega),
        k _ (by omega), Bool.and_comm]
      simp only [meet, ramOf, UInt64.lt_iff_toNat_lt]
      rfl
    rw [test]
    cases y : meet (first.toNat, last.toNat) (ramOf m j.toNat)
    case false =>
      refine ⟨by omega, by simp only [Mem.rounds_tick]; omega, k, z, fun i hi => ?_⟩
      by_cases q : i = j.toNat
      · rw [q, y]
      · exact no i (by omega)
    case true =>
      refine ⟨fun i hi => ?_, by simp only [Mem.rounds_put, Mem.rounds_tick]; omega, ?_⟩
      · rw [Mem.read_put]; exact (ite_eq_right hi).trans (k i hi)
      · rw [Mem.read_put, ite_eq_left (by rfl)]
        refine ⟨fun h => absurd h (by decide), fun h => ?_⟩
        rw [h j.toNat (by omega)] at y; cases y
  · rintro j m' ⟨hj, r, k, z, no⟩
    exact ⟨k, by omega, fun _ i hi => no i (by omega), fun _ => z⟩
  · refine ⟨by simp, by simp, fun j hj => ?_, by simp, by simp⟩
    rw [Mem.read_put]; exact ite_eq_right hj

end LeanBoot.Core.Mapping

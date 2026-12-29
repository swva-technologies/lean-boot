-- SPDX-License-Identifier: MIT
import LeanBoot.Mapping.Refinement.Loops

/-!
# Page mapping: what the loops that change entries do to the words

As in `Loops`, nothing here knows what the words mean.
-/

namespace LeanBoot.Core.Mapping

open Mem (word put)
open Rows

variable {w : UInt64} {m m' : Mem w}

/-! ## Changing entries -/

/-- Whether a change of the pages from `s` on, before `e`, changes this entry of `z` pages from
`p` on, which holds `v`. -/
def Hit (s e p z : Nat) (v : UInt64) : Prop := s ≤ p ∧ p + z ≤ e ∧ (z = 1 ∨ v % 4 ≠ 3)

/-- What a change makes of the word `v` at entry `i` of a table with row `r`. -/
noncomputable def hitCell (s e : Nat) (a : UInt64) (r : Nat × Nat) (i : Nat) (v : UInt64) : UInt64 :=
  open Classical in
  if Hit s e (r.1 + i * r.2) r.2 v then leaf (UInt64.ofNat (r.1 + i * r.2)) (UInt64.ofNat r.2) a
  else v

theorem hitCell_nat {s e : Nat} {a : UInt64} {r : Nat × Nat} {i : Nat} {v : UInt64} :
    (Hit s e (r.1 + i * r.2) r.2 v ∧
      hitCell s e a r i v = leaf (UInt64.ofNat (r.1 + i * r.2)) (UInt64.ofNat r.2) a) ∨
    (¬ Hit s e (r.1 + i * r.2) r.2 v ∧ hitCell s e a r i v = v) := by
  unfold hitCell
  by_cases h : Hit s e (r.1 + i * r.2) r.2 v
  · exact .inl ⟨h, ite_eq_left h⟩
  · exact .inr ⟨h, ite_eq_right h⟩

/-- The sizes that a row may have. -/
def Row (r : Nat × Nat) : Prop := r.1 < 2 ^ 27 ∧ (r.2 = 1 ∨ r.2 = 512 ∨ r.2 = 2 ^ 18)

theorem fillOne_did {t first last : UInt64} (a : UInt64) (ht : t < slots w)
    (hr : Row (rowOf m t.toNat)) (hl : last.toNat ≤ 2 ^ 27) :
    (∀ j, (fillOne m t first last a ht).read j =
      if 1536 + 512 * t.toNat ≤ j ∧ j < 1536 + 512 * t.toNat + 512 then
        hitCell first.toNat last.toNat a (rowOf m t.toNat) (j - (1536 + 512 * t.toNat)) (m.read j)
      else m.read j) ∧
    (fillOne m t first last a ht).rounds ≤ m.rounds + 512 := by
  have rl := room_le w
  have tl := slots_lt.mp ht
  have e := row_eq (m := m) ht
  unfold fillOne
  generalize part m t 0 (row_inside ht) = start at *
  generalize part m t 1 (row_inside ht) = size at *
  rw [← e] at hr ⊢
  obtain ⟨h1, h2⟩ := hr
  dsimp only at h1 h2 ⊢
  have s0 : 0 < size.toNat ∧ size.toNat ≤ 2 ^ 18 := by omega
  have en : (start + size * 512).toNat = start.toNat + size.toNat * 512 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]; omega
  split
  next g =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, en] at g
    have from_ : (if first < start then 0 else (first - start) / size).toNat ≤ 511 ∧
        ∀ i < (if first < start then 0 else (first - start) / size).toNat,
          start.toNat + i * size.toNat < first.toNat := by
      split
      · exact ⟨by decide, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      next c =>
        rw [UInt64.lt_iff_toNat_lt] at c
        have : ((first - start) / size).toNat = (first.toNat - start.toNat) / size.toNat := by
          rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
        rw [this]
        refine ⟨?_, fun i hi => ?_⟩
        · have : (first.toNat - start.toNat) / size.toNat < 512 :=
            (Nat.div_lt_iff_lt_mul s0.1).mpr (by omega)
          omega
        · have := (Nat.le_div_iff_mul_le s0.1).mp hi
          have := Nat.succ_mul i size.toNat
          omega
    generalize (if first < start then 0 else (first - start) / size) = f at from_
    obtain ⟨f1, f2⟩ := from_
    -- Before place `n` every entry is done.
    refine loop_rule (P := fun left i m' => i.toNat + left = f.toNat + 512 ∧
        m'.rounds + left = m.rounds + 512 ∧
        ∀ j, m'.read j =
          if 1536 + 512 * t.toNat ≤ j ∧ j < 1536 + 512 * t.toNat + min i.toNat 512 then
            hitCell first.toNat last.toNat a (start.toNat, size.toNat) (j - (1536 + 512 * t.toNat))
              (m.read j)
          else m.read j)
      (Q := fun m' => (∀ j, m'.read j =
          if 1536 + 512 * t.toNat ≤ j ∧ j < 1536 + 512 * t.toNat + 512 then
            hitCell first.toNat last.toNat a (start.toNat, size.toNat) (j - (1536 + 512 * t.toNat))
              (m.read j)
          else m.read j) ∧ m'.rounds ≤ m.rounds + 512) ?_ ?_ ?_
    · rintro left i m' ⟨hi, r, k⟩
      by_cases c : i < 512
      · rw [dite_eq_left c]
        have c' : i.toNat < 512 := UInt64.lt_iff_toNat_lt.mp c
        have i1 : (i + 1).toNat = i.toNat + 1 := succ_nat c' (by decide)
        have small : i.toNat * size.toNat ≤ 511 * 2 ^ 18 := Nat.mul_le_mul (by omega) s0.2
        have pn : (start + i * size).toNat = start.toNat + i.toNat * size.toNat := by
          simp only [UInt64.toNat_add, UInt64.toNat_mul]; omega
        have pe : start + i * size = UInt64.ofNat (start.toNat + i.toNat * size.toNat) := by
          rw [← pn, UInt64.ofNat_toNat]
        have pz : (start + i * size + size).toNat = start.toNat + i.toNat * size.toNat + size.toNat := by
          rw [UInt64.toNat_add, pn]; omega
        have here : m'.read (1536 + 512 * t.toNat + i.toNat) =
            m.read (1536 + 512 * t.toNat + i.toNat) := by rw [k, ite_eq_right (by omega)]
        have test : (first ≤ start + i * size && start + i * size + size ≤ last &&
            (size == 1 || cell m'.tick t i ht c % 4 != 3)) = true ↔
            Hit first.toNat last.toNat (start.toNat + i.toNat * size.toNat) size.toNat
              (m.read (1536 + 512 * t.toNat + i.toNat)) := by
          rw [cell_eq]
          simp only [cellAt, Mem.read_tick, here, Hit, Bool.and_eq_true, decide_eq_true_eq,
            Bool.or_eq_true, beq_iff_eq, bne_iff_ne, UInt64.le_iff_toNat_le, pn, pz,
            ← UInt64.toNat_inj (b := 1), UInt64.toNat_one, and_assoc]
        by_cases y : start + i * size < last
        · rw [ite_eq_left y]
          have step : ∀ m'' : Mem w, m''.rounds = m'.rounds + 1 → (∀ j, m''.read j =
              if j = 1536 + 512 * t.toNat + i.toNat then
                hitCell first.toNat last.toNat a (start.toNat, size.toNat) i.toNat (m.read j)
              else m'.read j) → (i + 1).toNat + left = f.toNat + 512 ∧
              m''.rounds + left = m.rounds + 512 ∧ ∀ j, m''.read j =
                if 1536 + 512 * t.toNat ≤ j ∧ j < 1536 + 512 * t.toNat + min (i + 1).toNat 512 then
                  hitCell first.toNat last.toNat a (start.toNat, size.toNat)
                    (j - (1536 + 512 * t.toNat)) (m.read j)
                else m.read j := by
            intro m'' hr hm
            refine ⟨by omega, by omega, fun j => ?_⟩
            rw [hm, i1]
            by_cases q : j = 1536 + 512 * t.toNat + i.toNat
            · rw [ite_eq_left q, ite_eq_left (by omega), show j - (1536 + 512 * t.toNat) = i.toNat by omega]
            · rw [ite_eq_right q, k]
              by_cases q' : 1536 + 512 * t.toNat ≤ j ∧ j < 1536 + 512 * t.toNat + min i.toNat 512
              · rw [ite_eq_left q', ite_eq_left (by omega)]
              · rw [ite_eq_right q', ite_eq_right (by omega)]
          by_cases y : (first ≤ start + i * size && start + i * size + size ≤ last &&
              (size == 1 || cell m'.tick t i ht c % 4 != 3)) = true
          · rw [ite_eq_left y]
            refine step _ (Mem.rounds_tick _) fun j => ?_
            rw [setCell_read]
            split
            next q =>
              rcases hitCell_nat (s := first.toNat) (e := last.toNat) (a := a)
                (r := (start.toNat, size.toNat)) (i := i.toNat) (v := m.read j) with ⟨_, z⟩ | ⟨z, _⟩
              · rw [z, pe]; simp only [UInt64.ofNat_toNat]
              · exact absurd (q ▸ test.mp y) z
            next => rfl
          · rw [ite_eq_right y]
            refine step _ (Mem.rounds_tick _) fun j => ?_
            split
            next q =>
              rcases hitCell_nat (s := first.toNat) (e := last.toNat) (a := a)
                (r := (start.toNat, size.toNat)) (i := i.toNat) (v := m.read j) with ⟨z, _⟩ | ⟨_, z⟩
              · exact absurd (test.mpr (q ▸ z)) y
              · rw [z, q]; exact here
            next => rfl
        · rw [ite_eq_right y]
          rw [UInt64.lt_iff_toNat_lt, pn] at y
          refine ⟨fun j => ?_, by simp only [Mem.rounds_tick]; omega⟩
          rw [Mem.read_tick, k]
          by_cases q : 1536 + 512 * t.toNat ≤ j ∧ j < 1536 + 512 * t.toNat + min i.toNat 512
          · rw [ite_eq_left q, ite_eq_left (by omega)]
          · rw [ite_eq_right q]
            split
            next q' =>
              rcases hitCell_nat (s := first.toNat) (e := last.toNat) (a := a)
                (r := (start.toNat, size.toNat)) (i := j - (1536 + 512 * t.toNat))
                (v := m.read j) with ⟨z, _⟩ | ⟨_, z⟩
              · have : i.toNat * size.toNat ≤ (j - (1536 + 512 * t.toNat)) * size.toNat :=
                  Nat.mul_le_mul_right _ (by omega)
                have := z.2.1
                dsimp only at this
                omega
              · exact z.symm
            next => rfl
      · rw [dite_eq_right c]
        have c' : 512 ≤ i.toNat := by
          rw [UInt64.lt_iff_toNat_lt] at c; exact Nat.le_of_not_lt c
        refine ⟨fun j => ?_, by simp only [Mem.rounds_tick]; omega⟩
        rw [Mem.read_tick, k, Nat.min_eq_right c']
    · rintro i m' ⟨hi, r, k⟩
      rw [Nat.min_eq_right (by omega)] at k
      exact ⟨k, by omega⟩
    · refine ⟨by simp, by simp, fun j => ?_⟩
      split
      next q =>
        rcases hitCell_nat (s := first.toNat) (e := last.toNat) (a := a)
          (r := (start.toNat, size.toNat)) (i := j - (1536 + 512 * t.toNat))
          (v := m.read j) with ⟨z, _⟩ | ⟨_, z⟩
        · have := f2 (j - (1536 + 512 * t.toNat)) (by omega)
          have := z.1
          dsimp only at this
          omega
        · exact z.symm
      next => rfl
  next g =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, en] at g
    refine ⟨fun j => ?_, by omega⟩
    split
    next q =>
      rcases hitCell_nat (s := first.toNat) (e := last.toNat) (a := a)
        (r := (start.toNat, size.toNat)) (i := j - (1536 + 512 * t.toNat))
        (v := m.read j) with ⟨z, _⟩ | ⟨_, z⟩
      · have : (j - (1536 + 512 * t.toNat)) * size.toNat ≤ 511 * size.toNat :=
          Nat.mul_le_mul_right _ (by omega)
        have := z.1
        have := z.2.1
        dsimp only at *
        omega
      · exact z.symm
    next => rfl

/-- The words of table `t`, seen from word `j`. -/
theorem fill_did (fits : (m.read 2).toNat ≤ room w) {first last : UInt64} (a : UInt64)
    (hr : ∀ t < (m.read 2).toNat, Row (rowOf m t)) (hl : last.toNat ≤ 2 ^ 27) :
    (∀ j < 1536, (fill m first last a).read j = m.read j) ∧
    (∀ t i, i < 512 → cellAt (fill m first last a) t i = if t < (m.read 2).toNat then
      hitCell first.toNat last.toNat a (rowOf m t) i (cellAt m t i) else cellAt m t i) ∧
    (fill m first last a).rounds ≤ m.rounds + 513 * (m.read 2).toNat := by
  have rl := room_le w
  unfold fill
  refine loop_rule (P := fun left t m' => t.toNat + left = (m.read 2).toNat ∧
      m'.rounds + 513 * left ≤ m.rounds + 513 * (m.read 2).toNat ∧
      (∀ j < 1536, m'.read j = m.read j) ∧
      ∀ t' i, i < 512 → cellAt m' t' i = if t' < t.toNat then
        hitCell first.toNat last.toNat a (rowOf m t') i (cellAt m t' i) else cellAt m t' i)
    (Q := fun m' => (∀ j < 1536, m'.read j = m.read j) ∧
      (∀ t i, i < 512 → cellAt m' t i = if t < (m.read 2).toNat then
        hitCell first.toNat last.toNat a (rowOf m t) i (cellAt m t i) else cellAt m t i) ∧
      m'.rounds ≤ m.rounds + 513 * (m.read 2).toNat) ?_ ?_ ?_
  · rintro left t m' ⟨ht, r, k, c⟩
    have ts : t < slots w := slots_lt.mpr (by omega)
    have t1 : (t + 1).toNat = t.toNat + 1 := succ_nat (n := 248) (by omega) (by decide)
    have re : ∀ t < 248, rowOf m'.tick t = rowOf m t := fun t ht => by
      unfold rowOf; rw [Mem.read_tick, Mem.read_tick, k _ (by omega), k _ (by omega)]
    obtain ⟨d, d'⟩ := fillOne_did (m := m'.tick) (first := first) a ts
      (by rw [re _ (by omega)]; exact hr _ (by omega)) hl
    rw [dite_eq_left ts]
    refine ⟨by omega, by simp only [Mem.rounds_tick] at d'; omega, fun j hj => ?_, fun t' i hi => ?_⟩
    · rw [d, ite_eq_right (by omega)]; exact k j hj
    · unfold cellAt at c ⊢
      rw [d, t1, re _ (by omega)]
      by_cases q : t' = t.toNat
      · subst q
        rw [ite_eq_left (by omega), ite_eq_left (by omega), Mem.read_tick, c _ i hi, ite_eq_right (by omega),
          Nat.add_sub_cancel_left]
      · rw [ite_eq_right (by omega), Mem.read_tick, c _ i hi]
        by_cases q' : t' < t.toNat
        · rw [ite_eq_left q', ite_eq_left (by omega)]
        · rw [ite_eq_right q', ite_eq_right (by omega)]
  · rintro t m' ⟨ht, r, k, c⟩
    rw [show t.toNat = (m.read 2).toNat by omega] at c
    exact ⟨k, c, by omega⟩
  · exact ⟨by simp, by simp, fun _ _ => rfl, fun t i _ => (ite_eq_right (Nat.not_lt_zero t)).symm⟩

end LeanBoot.Core.Mapping

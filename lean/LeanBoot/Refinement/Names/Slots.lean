-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Names.Loops
import LeanBoot.Text.Refinement

/-!
# Directories: what is read of a slot

Each number that the core makes of a slot is the one of the specification.
-/

namespace LeanBoot.Core.Names

open LeanBoot.Spec.Names

variable {n : UInt64} (t : Input n)

/-- A slot that is inside the directory. `s` is where it starts. -/
structure Slot (n s : UInt64) (k : Nat) : Prop where
  /-- It starts there. -/
  start : s.toNat = 32 * k
  /-- It ends inside. -/
  inside : 32 * k + 32 ≤ n.toNat

variable {t} {s : UInt64} {k : Nat}

theorem Slot.at_ (h : Slot n s k) {o : UInt64} (ho : o.toNat < 32) :
    (t.at (s + o)).toNat = (t.view.byte (32 * k + o.toNat)).toNat := by
  have := n.toNat_lt
  have := h.start
  have := h.inside
  rw [at_eq, add_eq (by omega), h.start]

theorem Slot.at_zero (h : Slot n s k) : (t.at s).toNat = (t.view.byte (32 * k)).toNat := by
  rw [at_eq, h.start]

theorem Slot.half (h : Slot n s k) {o : UInt64} (ho : o.toNat < 31) :
    (t.half (s + o)).toNat = t.view.little (32 * k + o.toNat) 2 := by
  have := n.toNat_lt
  have := h.start
  have := h.inside
  have e : (s + o).toNat = 32 * k + o.toNat := by rw [add_eq (by omega), h.start]
  rw [half_eq _ _ (by omega), e]

theorem Slot.word (h : Slot n s k) {o : UInt64} (ho : o.toNat < 29) :
    (t.word (s + o)).toNat = t.view.little (32 * k + o.toNat) 4 := by
  have := n.toNat_lt
  have := h.start
  have := h.inside
  have e : (s + o).toNat = 32 * k + o.toNat := by rw [add_eq (by omega), h.start]
  rw [word_eq _ _ (by omega), e]

theorem slot_of {k : UInt64} (h : k.toNat < n.toNat / 32) : Slot n (32 * k) k.toNat := by
  have := n.toNat_lt
  have e : (32 : UInt64).toNat = 32 := rfl
  exact ⟨by rw [mul_eq (by rw [e]; omega), e], by omega⟩

theorem Slot.attributes (h : Slot n s k) :
    (Names.attributes t s).toNat = Spec.Names.attributes t.view k := h.at_ (by decide)

/-- Equality with a number, in both kinds of numbers. -/
theorem eq_iff {a b : UInt64} {x : Nat} (h : a.toNat = x) : a = b ↔ x = b.toNat := by
  rw [← UInt64.toNat_inj, h]

theorem Slot.wanted (h : Slot n s k) {label : UInt64} :
    Names.wanted t label s = Spec.Names.wanted t.view (label ≠ 0) k := by
  have a := h.attributes (t := t)
  have e1 := eq_iff (b := 0xe5) (h.at_zero (t := t))
  have e2 := eq_iff (b := 15) (a := Names.attributes t s % 64)
    (x := Spec.Names.attributes t.view k % 64) (by rw [UInt64.toNat_mod, a]; rfl)
  have e3 := eq_iff (b := 1) (a := Names.attributes t s / 8 % 2)
    (x := Spec.Names.attributes t.view k / 8 % 2) (by rw [UInt64.toNat_mod, UInt64.toNat_div, a]; rfl)
  unfold Names.wanted Spec.Names.wanted
  rw [Bool.eq_iff_iff]
  have l1 : (0xe5 : UInt64).toNat = 0xe5 := rfl
  have l2 : (15 : UInt64).toNat = 15 := rfl
  rw [l1] at e1
  rw [l2] at e2
  rw [UInt64.toNat_one] at e3
  simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, e1, e2, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  by_cases c : Spec.Names.attributes t.view k / 8 % 2 = 1
  · rw [ite_eq_left (e3.mpr c)]; simp [c]
  · rw [ite_eq_right (mt e3.mp c)]; simp [c]

theorem turn_eq {s x : UInt64} {a b : Nat} (hs : s.toNat = a) (hx : x.toNat = b) (ha : a < 256)
    (hb : b < 256) : (turn s x).toNat = (a % 2 * 128 + a / 2 + b) % 256 := by
  subst hs hx
  unfold turn
  simp only [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div,
    UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem Slot.checksum (h : Slot n s k) :
    (Names.checksum t s).toNat = Spec.Names.checksum t.view k := by
  have b : ∀ i, (t.view.byte i).toNat < 256 := fun i => (t.view.byte i).toNat_lt
  have m : ∀ x : Nat, x % 256 < 256 := fun x => Nat.mod_lt _ (by decide)
  unfold Names.checksum Spec.Names.checksum
  simp only [show List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] from rfl, List.foldl]
  refine turn_eq ?_ (h.at_ (by decide)) (m _) (b _)
  refine turn_eq ?_ (h.at_ (by decide)) (m _) (b _)
  refine turn_eq ?_ (h.at_ (by decide)) (m _) (b _)
  refine turn_eq ?_ (h.at_ (by decide)) (m _) (b _)
  refine turn_eq ?_ (h.at_ (by decide)) (m _) (b _)
  refine turn_eq ?_ (h.at_ (by decide)) (m _) (b _)
  refine turn_eq ?_ (h.at_ (by decide)) (m _) (b _)
  refine turn_eq ?_ (h.at_ (by decide)) (m _) (b _)
  refine turn_eq ?_ (h.at_ (by decide)) (m _) (b _)
  refine turn_eq ?_ (h.at_ (by decide)) (m _) (b _)
  exact turn_eq rfl h.at_zero (by decide) (b _)

/-- The slot `j + 1` before one that is inside is inside too. -/
theorem slot_before {k j : UInt64} (h : k.toNat < n.toNat / 32) (hj : j.toNat < k.toNat) :
    Slot n (32 * (k - 1 - j)) (k.toNat - 1 - j.toNat) := by
  have e1 : (k - 1).toNat = k.toNat - 1 := sub_eq (by rw [UInt64.toNat_one]; omega)
  have e : (k - 1 - j).toNat = k.toNat - 1 - j.toNat := by rw [sub_eq (by omega), e1]
  rw [← e]
  exact slot_of (by omega)

theorem isPart_eq {k sum j : UInt64} (h : k.toNat < n.toNat / 32)
    (hs : sum.toNat = Spec.Names.checksum t.view k.toNat) (hj : j.toNat < 20) :
    Names.isPart t k sum j = Spec.Names.isPart t.view k.toNat j.toNat := by
  unfold Names.isPart Spec.Names.isPart
  by_cases c : j.toNat < k.toNat
  · rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr c)]
    have v := slot_before h c
    generalize 32 * (k - 1 - j) = s at v
    generalize k.toNat - 1 - j.toNat = p at v
    have e2 := eq_iff (b := 15) (a := Names.attributes t s % 64)
      (x := Spec.Names.attributes t.view p % 64) (by rw [UInt64.toNat_mod, v.attributes]; rfl)
    have e3 := eq_iff (b := sum) (v.at_ (t := t) (o := 13) (by decide))
    have e4 := eq_iff (b := j + 1) (v.at_zero (t := t))
    have e5 := eq_iff (b := j + 65) (v.at_zero (t := t))
    have l1 : (15 : UInt64).toNat = 15 := rfl
    have l2 : (13 : UInt64).toNat = 13 := rfl
    have l3 : (j + 1).toNat = j.toNat + 1 := add_eq (by rw [UInt64.toNat_one]; omega)
    have l4 : (j + 65).toNat = j.toNat + 65 := add_eq (by
      rw [show (65 : UInt64).toNat = 65 from rfl]; omega)
    rw [l1] at e2
    rw [l2, hs] at e3
    rw [l3] at e4
    rw [l4] at e5
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, e2, e3, e4, e5, c, true_and,
      and_assoc]
  · rw [ite_eq_right (mt UInt64.lt_iff_toNat_lt.mp c)]; simp [c]

theorem isLast_eq {k j : UInt64} (h : k.toNat < n.toNat / 32) (hj : j.toNat < 20)
    (c : j.toNat < k.toNat) :
    Names.isLast t k j = Spec.Names.isLast t.view k.toNat j.toNat := by
  unfold Names.isLast Spec.Names.isLast
  have v := slot_before h c
  have e5 := eq_iff (b := j + 65) (v.at_zero (t := t))
  have l4 : (j + 65).toNat = j.toNat + 65 := add_eq (by
    rw [show (65 : UInt64).toNat = 65 from rfl]; omega)
  rw [l4] at e5
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, e5]

theorem place_eq {o : UInt64} (h : o.toNat < 13) :
    (Names.unitPlace o).toNat = Spec.Names.unitPlace o.toNat ∧
      Spec.Names.unitPlace o.toNat < 31 := by
  unfold Names.unitPlace Spec.Names.unitPlace
  have c1 : o < 5 ↔ o.toNat < 5 := UInt64.lt_iff_toNat_lt
  have c2 : o < 11 ↔ o.toNat < 11 := UInt64.lt_iff_toNat_lt
  by_cases a : o.toNat < 5
  · rw [ite_eq_left (c1.mpr a), ite_eq_left a]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [ite_eq_right (mt c1.mp a), ite_eq_right a]
  by_cases b : o.toNat < 11
  · rw [ite_eq_left (c2.mpr b), ite_eq_left b]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rw [ite_eq_right (mt c2.mp b), ite_eq_right b]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega

theorem unit_eq {k i : UInt64} (h : k.toNat < n.toNat / 32) (hi : i.toNat / 13 < k.toNat) :
    (Names.unit t k i).toNat = Spec.Names.unit t.view k.toNat i.toNat := by
  have d : (i / 13).toNat = i.toNat / 13 := UInt64.toNat_div _ _
  have r : (i % 13).toNat = i.toNat % 13 := UInt64.toNat_mod _ _
  have v := slot_before (j := i / 13) h (by rw [d]; exact hi)
  obtain ⟨p1, p2⟩ := place_eq (o := i % 13) (by rw [r]; exact Nat.mod_lt _ (by decide))
  unfold Names.unit Spec.Names.unit
  rw [v.half (by rw [p1]; exact p2), p1, r, d]

theorem lower_eq (x : UInt64) : (Names.lower x).toNat = Spec.Names.lower x.toNat := by
  have c : (65 ≤ x ∧ x ≤ 90) ↔ (65 ≤ x.toNat ∧ x.toNat ≤ 90) :=
    and_congr UInt64.le_iff_toNat_le UInt64.le_iff_toNat_le
  unfold Names.lower Spec.Names.lower
  by_cases a : 65 ≤ x.toNat ∧ x.toNat ≤ 90
  · rw [ite_eq_left (c.mpr a), ite_eq_left a]
    exact add_eq (by rw [show (32 : UInt64).toNat = 32 from rfl]; omega)
  · rw [ite_eq_right (mt c.mp a), ite_eq_right a]

theorem case_eq {c : Prop} [Decidable c] {d : Prop} [Decidable d] (h : c ↔ d) (x : UInt64) :
    (if c then Names.lower x else x).toNat =
      if d then Spec.Names.lower x.toNat else x.toNat := by
  by_cases a : d
  · rw [ite_eq_left (h.mpr a), ite_eq_left a, lower_eq]
  · rw [ite_eq_right (mt h.mp a), ite_eq_right a]

theorem Slot.shortUnit (h : Slot n s k) {label : Bool} {base i : UInt64}
    (hb : base.toNat = baseLength t.view label k) (small : base.toNat ≤ 11)
    (hi : i.toNat < shortLength t.view label k) (end3 : endLength t.view label k ≤ 3) :
    (Names.shortUnit t s base i).toNat = Spec.Names.shortUnit t.view label k i.toNat := by
  have hc := h.at_ (t := t) (o := 12) (by decide)
  have c1 : t.at (s + 12) / 8 % 2 = 1 ↔ (t.view.byte (32 * k + 12)).toNat / 8 % 2 = 1 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div, hc]; exact Iff.rfl
  have c2 : t.at (s + 12) / 16 % 2 = 1 ↔ (t.view.byte (32 * k + 12)).toNat / 16 % 2 = 1 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div, hc]; exact Iff.rfl
  have ib : i < base ↔ i.toNat < baseLength t.view label k := by
    rw [UInt64.lt_iff_toNat_lt, hb]
  have ie : i = base ↔ i.toNat = baseLength t.view label k := by
    rw [← UInt64.toNat_inj, hb]
  unfold shortLength at hi
  unfold Names.shortUnit Spec.Names.shortUnit
  dsimp only
  by_cases a : i.toNat < baseLength t.view label k
  · rw [ite_eq_left (ib.mpr a), ite_eq_left a]
    have x := h.at_ (t := t) (o := i) (by omega)
    have c3 : (i = 0 ∧ t.at (s + i) = 5) ↔
        (i.toNat = 0 ∧ (t.view.byte (32 * k + i.toNat)).toNat = 5) := by
      rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, x]; exact Iff.rfl
    by_cases z : i.toNat = 0 ∧ (t.view.byte (32 * k + i.toNat)).toNat = 5
    · rw [ite_eq_left (c3.mpr z), ite_eq_left z]; rfl
    · rw [ite_eq_right (mt c3.mp z), ite_eq_right z, case_eq c1, x]
  rw [ite_eq_right (mt ib.mp a), ite_eq_right a]
  by_cases b : i.toNat = baseLength t.view label k
  · rw [ite_eq_left (ie.mpr b), ite_eq_left b]; rfl
  · rw [ite_eq_right (mt ie.mp b), ite_eq_right b, case_eq c2]
    have e1 : (i - base).toNat = i.toNat - baseLength t.view label k := by
      rw [sub_eq (by omega), hb]
    have less : i.toNat - baseLength t.view label k ≤ 3 := by
      split at hi <;> omega
    have x : (t.at (s + 7 + (i - base))).toNat =
        (t.view.byte (32 * k + 7 + (i.toNat - baseLength t.view label k))).toNat := by
      have := n.toNat_lt
      have := h.inside
      have := h.start
      have s7 : (s + 7).toNat = 32 * k + 7 := by
        rw [add_eq (by rw [show (7 : UInt64).toNat = 7 from rfl]; omega), h.start]; rfl
      rw [at_eq, add_eq (by omega), s7, e1]
    rw [x]

theorem fold_eq (x : UInt64) : (Names.fold x).toNat = Spec.Names.fold x.toNat := by
  have c : ((65 ≤ x && x ≤ 90) || (192 ≤ x && x ≤ 222 && x ≠ 215)) = true ↔
      (65 ≤ x.toNat ∧ x.toNat ≤ 90 ∨ 192 ≤ x.toNat ∧ x.toNat ≤ 222 ∧ x.toNat ≠ 215) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, ne_eq,
      ← UInt64.toNat_inj, and_assoc]
    exact Iff.rfl
  unfold Names.fold Spec.Names.fold
  by_cases a : 65 ≤ x.toNat ∧ x.toNat ≤ 90 ∨ 192 ≤ x.toNat ∧ x.toNat ≤ 222 ∧ x.toNat ≠ 215
  · rw [ite_eq_left (c.mpr a), ite_eq_left a]
    exact add_eq (by rw [show (32 : UInt64).toNat = 32 from rfl]; omega)
  · rw [ite_eq_right (mt c.mp a), ite_eq_right a]

end LeanBoot.Core.Names

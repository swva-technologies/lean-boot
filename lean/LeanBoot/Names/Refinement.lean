-- SPDX-License-Identifier: MIT
import LeanBoot.DeviceTree.Refinement.Linked
import LeanBoot.Names.Impl
import LeanBoot.Names.Spec

/-!
# Directories: the loops

`seek` finds the first number with a property, and `fill` writes a row of words.
-/

namespace LeanBoot.Core.Names

open LeanBoot.Spec.Names (first)

variable {n w : UInt64}

theorem add_eq {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem mul_eq {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

theorem sub_eq {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

theorem first_bounds (q : Nat → Bool) : ∀ most x, x ≤ first q most x ∧ first q most x ≤ x + most
  | 0, x => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | most + 1, x => by
    unfold first
    split
    · omega
    · have := first_bounds q most (x + 1); omega

/-- What a search leaves behind. -/
structure Sought (m m' : Mem w) (to : UInt64) (most found : Nat) : Prop where
  /-- The answer is in its word. -/
  found : (m'.read to.toNat).toNat = found
  /-- No other changed. -/
  others : ∀ j, j ≠ to.toNat → m'.read j = m.read j
  /-- There was one round for each number at most. -/
  rounds : m'.rounds ≤ m.rounds + most

theorem seek_did {m : Mem w} {most x to : UInt64} {h : to.toNat < 32}
    {p : UInt64 → Mem w → Bool} {q : Nat → Bool} (small : x.toNat + most.toNat < 2 ^ 64)
    (hp : ∀ i m', (∀ j, j ≠ to.toNat → m'.read j = m.read j) → x.toNat ≤ i.toNat →
      i.toNat < x.toNat + most.toNat → p i m' = q i.toNat) :
    Sought m (seek m most x to h p) to most.toNat (first q most.toNat x.toNat) := by
  unfold seek
  refine loop_rule
    (P := fun left i m' => i.toNat + left = x.toNat + most.toNat ∧ x.toNat ≤ i.toNat ∧
      m'.rounds + left = m.rounds + most.toNat ∧ (∀ j, j ≠ to.toNat → m'.read j = m.read j) ∧
      (m'.read to.toNat).toNat = x.toNat + most.toNat ∧
      first q left i.toNat = first q most.toNat x.toNat)
    (Q := fun m' => Sought m m' to most.toNat (first q most.toNat x.toNat)) ?_ ?_ ?_
  · intro left i m' ⟨h1, h2, h3, h4, h5, h6⟩
    rw [hp i m'.tick h4 h2 (by omega)]
    rw [first] at h6
    by_cases c : q i.toNat = true
    · rw [ite_eq_left c] at h6 ⊢
      refine ⟨by simp [h6], fun j hj => ?_, by simp; omega⟩
      rw [Mem.read_put, ite_eq_right hj]; exact h4 j hj
    · rw [ite_eq_right c] at h6 ⊢
      have e : (i + 1).toNat = i.toNat + 1 := add_eq (by rw [UInt64.toNat_one]; omega)
      refine ⟨by omega, by omega, by simp; omega, h4, h5, ?_⟩
      rw [e]; exact h6
  · intro i m' ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, h4, by omega⟩
    rw [h5, ← h6]; exact h1.symm
  · refine ⟨rfl, Nat.le_refl _, by simp, fun j hj => ?_, ?_, rfl⟩
    · rw [Mem.read_put, ite_eq_right hj]
    · rw [Mem.read_put, ite_eq_left rfl, add_eq small]

/-- What filling leaves behind. -/
structure Filled (m m' : Mem w) (count to : UInt64) (f : UInt64 → UInt64) : Prop where
  /-- The row is written. -/
  row : ∀ i, i < count.toNat → m'.read (to.toNat + i) = f (UInt64.ofNat i)
  /-- No other word changed. -/
  others : ∀ j, j < to.toNat ∨ to.toNat + count.toNat ≤ j → m'.read j = m.read j
  /-- There was one round for each word. -/
  rounds : m'.rounds ≤ m.rounds + count.toNat

theorem fill_did {m : Mem w} {count to : UInt64} {hc : count.toNat < 32} {f : UInt64 → UInt64}
    (room : to.toNat + (m.read count.toNat).toNat ≤ w.toNat) :
    Filled m (fill m count hc to fun i _ => f i) (m.read count.toNat) to f := by
  have hw := w.toNat_lt
  unfold fill
  rw [Mem.word_eq]
  generalize m.read count.toNat = c at room
  refine loop_rule
    (P := fun left i m' => i.toNat + left = c.toNat ∧ m'.rounds = m.rounds + i.toNat ∧
      (∀ k, k < i.toNat → m'.read (to.toNat + k) = f (UInt64.ofNat k)) ∧
      ∀ j, j < to.toNat ∨ to.toNat + i.toNat ≤ j → m'.read j = m.read j)
    (Q := fun m' => Filled m m' c to f) ?_ ?_ ?_
  · intro left i m' ⟨h1, h2, h3, h4⟩
    have e : (i + 1).toNat = i.toNat + 1 := add_eq (by rw [UInt64.toNat_one]; omega)
    have a : (to + i).toNat = to.toNat + i.toNat := add_eq (by omega)
    dsimp only
    rw [dite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by omega))]
    refine ⟨by omega, by simp; omega, fun k hk => ?_, fun j hj => ?_⟩
    · rw [Mem.read_set, a]
      by_cases last : k = i.toNat
      · rw [ite_eq_left (by omega), last]; simp
      · rw [ite_eq_right (by omega)]; exact h3 k (by omega)
    · rw [Mem.read_set, a, ite_eq_right (by omega)]; exact h4 j (by omega)
  · intro i m' ⟨h1, h2, h3, h4⟩
    have h1 : i.toNat = c.toNat := h1
    rw [h1] at h2 h3 h4
    exact ⟨h3, h4, Nat.le_of_eq h2⟩
  · refine ⟨by simp, by simp, fun k hk => ?_, fun _ _ => rfl⟩
    simp at hk

end LeanBoot.Core.Names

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

/-!
# Directories: the core keeps its promises

`finder` is the linked call that finds the next entry, and `comparer` the one that compares a name
with it, each beside its specification.
-/

namespace LeanBoot.Core.Names

open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Spec.Names (Entry first baseLength endLength shortLength longLength)

variable {n w : UInt64}

/-! ## Long names -/

/-- What reading the long name leaves behind. -/
structure Long (b : Bytes) (k : Nat) (m m' : Mem w) : Prop where
  /-- How long it is. -/
  length : (m'.read 8).toNat = longLength b k
  /-- Its units. -/
  units : ∀ i < longLength b k, (m'.read (32 + i)).toNat = Spec.Names.unit b k i
  /-- What stays. -/
  others : ∀ j, j < 32 ∧ j ≠ 8 ∧ j ≠ 11 ∨ 288 ≤ j → m'.read j = m.read j
  /-- What it costs. -/
  rounds : m'.rounds ≤ m.rounds + 535

theorem parts_le (b : Bytes) (k : Nat) : Spec.Names.parts b k ≤ 20 ∧ Spec.Names.parts b k ≤ k := by
  unfold Spec.Names.parts
  dsimp only
  generalize first _ 20 0 = j
  split
  case isTrue h =>
    obtain ⟨h1, h2⟩ := h
    unfold Spec.Names.isPart at h2
    have := (decide_eq_true_iff.mp h2).1
    omega
  case isFalse => omega

theorem readLong_did (t : Input n) {k : UInt64} (h : k.toNat < n.toNat / 32) (m : Mem w)
    (hw : 640 ≤ w.toNat) : Long t.view k.toNat m (readLong t k m) := by
  have hs := (slot_of h).checksum (t := t)
  generalize hm : readLong t k m = m'
  unfold readLong at hm
  dsimp only at hm
  generalize Names.checksum t (32 * k) = sum at hs hm
  have a := seek_did (m := m) (most := 20) (x := 0) (to := 11) (h := by decide)
    (p := fun j _ => !Names.isPart t k sum j || Names.isLast t k j)
    (q := fun j => !Spec.Names.isPart t.view k.toNat j || Spec.Names.isLast t.view k.toNat j)
    (by decide) (fun j _ _ _ hj => by
      have hj : j.toNat < 20 := by simpa using hj
      rw [isPart_eq h hs hj]
      by_cases c : j.toNat < k.toNat
      · rw [isLast_eq h hj c]
      · have : Spec.Names.isPart t.view k.toNat j.toNat = false := by
          unfold Spec.Names.isPart; simp [c]
        rw [this]; rfl)
  generalize seek m 20 0 11 _ _ = m1 at hm a
  have f1 := a.found
  have l11 : (11 : UInt64).toNat = 11 := rfl
  have l20 : (20 : UInt64).toNat = 20 := rfl
  have l0 : (0 : UInt64).toNat = 0 := rfl
  rw [l11, l20, l0] at f1
  rw [Mem.word_eq, l11] at hm
  have pe : (if (decide (m1.read 11 < 20) && Names.isPart t k sum (m1.read 11)) = true
      then m1.read 11 + 1 else 0).toNat = Spec.Names.parts t.view k.toNat := by
    unfold Spec.Names.parts
    dsimp only
    rw [← f1]
    generalize m1.read 11 = j
    by_cases c : j.toNat < 20
    · rw [isPart_eq h hs c]
      have c' : j < 20 := UInt64.lt_iff_toNat_lt.mpr c
      by_cases d : Spec.Names.isPart t.view k.toNat j.toNat = true
      · rw [ite_eq_left (by simp [c', d]), ite_eq_left ⟨c, d⟩]
        exact add_eq (by rw [UInt64.toNat_one]; omega)
      · rw [ite_eq_right (by simp [d]), ite_eq_right (fun x => d x.2)]; rfl
    · have c' : ¬ j < 20 := mt UInt64.lt_iff_toNat_lt.mp c
      rw [ite_eq_right (by simp [c']), ite_eq_right (fun x => c x.1)]; rfl
  generalize (if (decide (m1.read 11 < 20) && Names.isPart t k sum (m1.read 11)) = true
      then m1.read 11 + 1 else 0) = parts at pe hm
  obtain ⟨p1, p2⟩ := parts_le t.view k.toNat
  have l13 : (13 : UInt64).toNat = 13 := rfl
  have e13 : (13 * parts).toNat = 13 * Spec.Names.parts t.view k.toNat := by
    rw [mul_eq (by rw [l13]; omega), pe]; rfl
  have b := seek_did (m := m1) (most := 13 * parts) (x := 0) (to := 11) (h := by decide)
    (p := fun i _ => Names.unit t k i = 0)
    (q := fun i => Spec.Names.unit t.view k.toNat i = 0)
    (by rw [e13, l0]; omega) (fun i _ _ _ hi => by
      rw [e13, l0] at hi
      have u := unit_eq (t := t) (i := i) h (by omega)
      exact decide_eq_decide.mpr (by rw [← u, ← UInt64.toNat_inj]; exact Iff.rfl))
  generalize seek m1 (13 * parts) 0 11 _ _ = m2 at hm b
  have f2 := b.found
  rw [l11, e13, l0] at f2
  rw [Mem.word_eq, l11] at hm
  have le : (if m2.read 11 ≤ 255 then m2.read 11 else 0).toNat = longLength t.view k.toNat := by
    unfold longLength
    dsimp only
    rw [← f2]
    have c : m2.read 11 ≤ 255 ↔ (m2.read 11).toNat ≤ 255 := UInt64.le_iff_toNat_le
    by_cases d : (m2.read 11).toNat ≤ 255
    · rw [ite_eq_left (c.mpr d), ite_eq_left d]
    · rw [ite_eq_right (mt c.mp d), ite_eq_right d]; rfl
  have short : longLength t.view k.toNat ≤ 255 ∧
      longLength t.view k.toNat ≤ 13 * Spec.Names.parts t.view k.toNat := by
    have := (first_bounds (fun i => Spec.Names.unit t.view k.toNat i = 0)
      (13 * Spec.Names.parts t.view k.toNat) 0).2
    unfold longLength
    dsimp only
    split <;> omega
  generalize (if m2.read 11 ≤ 255 then m2.read 11 else 0) = length at le hm
  have l8 : (8 : UInt64).toNat = 8 := rfl
  have l32 : (32 : UInt64).toNat = 32 := rfl
  have r8 : (Mem.put m2 8 length).read 8 = length := by simp
  have r8' : (Mem.put m2 8 length).read (8 : UInt64).toNat = length := by simp
  have c := fill_did (m := Mem.put m2 8 length) (count := 8) (to := 32) (hc := by decide)
    (f := fun i => Names.unit t k i) (by rw [r8', l32, le]; omega)
  rw [hm, r8'] at c
  have ra := a.rounds
  have rb := b.rounds
  have rc := c.rounds
  have row := c.row
  have co := c.others
  rw [le] at rc row co
  rw [l32] at row co
  rw [l20] at ra
  rw [e13] at rb
  rw [Mem.rounds_put] at rc
  refine ⟨?_, fun i hi => ?_, fun j hj => ?_, by omega⟩
  · rw [co 8 (by omega), r8, le]
  · rw [row i hi]
    have ei : (UInt64.ofNat i).toNat = i := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [unit_eq h (by rw [ei]; omega), ei]
  · rw [co j (by omega), Mem.read_put, l8, ite_eq_right (by omega),
      b.others j (by rw [l11]; omega), a.others j (by rw [l11]; omega)]

/-! ## Short names -/

theorem trimmed_le (b : Bytes) (place count : Nat) : Spec.Names.trimmed b place count ≤ count :=
  Nat.sub_le _ _

theorem trim_did (t : Input n) {place count to : UInt64} {m : Mem w} (h : to.toNat < 32)
    (hp : place.toNat + count.toNat ≤ n.toNat) (hc : count.toNat < 32) :
    ((trim t place count m to h).read to.toNat).toNat =
      Spec.Names.trimmed t.view place.toNat count.toNat ∧
    (∀ j, j ≠ to.toNat → (trim t place count m to h).read j = m.read j) ∧
    (trim t place count m to h).rounds ≤ m.rounds + count.toNat := by
  have hn := n.toNat_lt
  generalize hm : trim t place count m to h = m'
  unfold trim at hm
  dsimp only at hm
  have l0 : (0 : UInt64).toNat = 0 := rfl
  have a := seek_did (m := m) (most := count) (x := 0) (to := to) (h := h)
    (p := fun j _ => t.at (place + (count - 1 - j)) ≠ 32)
    (q := fun j => (t.view.byte (place.toNat + (count.toNat - 1 - j))).toNat ≠ 32)
    (by rw [l0]; omega) (fun j _ _ _ hj => by
      rw [l0] at hj
      have e1 : (count - 1).toNat = count.toNat - 1 := sub_eq (by rw [UInt64.toNat_one]; omega)
      have e2 : (count - 1 - j).toNat = count.toNat - 1 - j.toNat := by
        rw [sub_eq (by omega), e1]
      have e := at_eq t (place + (count - 1 - j))
      rw [add_eq (by omega), e2] at e
      have := eq_iff (b := 32) e
      rw [show (32 : UInt64).toNat = 32 from rfl] at this
      simp only [ne_eq, this])
  generalize seek m count 0 to h _ = m1 at hm a
  have f1 := a.found
  rw [l0] at f1
  have le := (first_bounds (fun j =>
    decide ((t.view.byte (place.toNat + (count.toNat - 1 - j))).toNat ≠ 32)) count.toNat 0).2
  rw [Mem.word_eq] at hm
  subst hm
  refine ⟨?_, fun j hj => ?_, a.rounds⟩
  · rw [Mem.read_put, ite_eq_left rfl, sub_eq (by rw [f1]; omega), f1]; rfl
  · rw [Mem.read_put, ite_eq_right hj]; exact a.others j hj

/-- What reading the short name leaves behind. -/
structure Short (b : Bytes) (label : Bool) (k : Nat) (m m' : Mem w) : Prop where
  /-- How long it is. -/
  length : (m'.read 9).toNat = shortLength b label k
  /-- Its units. -/
  units : ∀ i < shortLength b label k, (m'.read (288 + i)).toNat = Spec.Names.shortUnit b label k i
  /-- What stays. -/
  others : ∀ j, j < 288 ∧ j ≠ 9 ∧ j ≠ 12 ∧ j ≠ 13 ∨ 320 ≤ j → m'.read j = m.read j
  /-- What it costs. -/
  rounds : m'.rounds ≤ m.rounds + 23

theorem readShort_did (t : Input n) {s label : UInt64} {k : Nat} (h : Slot n s k) (m : Mem w)
    (hw : 640 ≤ w.toNat) :
    Short t.view (label ≠ 0) k m (readShort t label s m) := by
  have hn := n.toNat_lt
  have hs := h.start
  have hi := h.inside
  have l8 : (8 : UInt64).toNat = 8 := rfl
  have l3 : (3 : UInt64).toNat = 3 := rfl
  have l0 : (0 : UInt64).toNat = 0 := rfl
  have l11 : (11 : UInt64).toNat = 11 := rfl
  have l12 : (12 : UInt64).toNat = 12 := rfl
  have l13 : (13 : UInt64).toNat = 13 := rfl
  have l9 : (9 : UInt64).toNat = 9 := rfl
  have l288 : (288 : UInt64).toNat = 288 := rfl
  have c1 : (if label = 0 then (8 : UInt64) else 11).toNat =
      if decide (label ≠ 0) = true then 11 else 8 := by
    by_cases x : label = 0 <;> simp [x]
  have c2 : (if label = 0 then (3 : UInt64) else 0).toNat =
      if decide (label ≠ 0) = true then 0 else 3 := by
    by_cases x : label = 0 <;> simp [x]
  have b1 : (if decide (label ≠ 0) = true then 11 else 8) ≤ 11 := by split <;> omega
  have b2 : (if decide (label ≠ 0) = true then 0 else 3) ≤ 3 := by split <;> omega
  generalize hm : readShort t label s m = m'
  unfold readShort at hm
  dsimp only at hm
  obtain ⟨a1, a2, a3⟩ := trim_did t (place := s) (count := if label = 0 then 8 else 11) (to := 12)
    (m := m) (by decide) (by rw [c1]; omega) (by rw [c1]; omega)
  generalize trim t s (if label = 0 then 8 else 11) m 12 = m1 at hm a1 a2 a3
  have s8 : (s + 8).toNat = 32 * k + 8 := by rw [add_eq (by omega), hs]; rfl
  obtain ⟨d1, d2, d3⟩ := trim_did t (place := s + 8) (count := if label = 0 then 3 else 0)
    (to := 13) (m := m1) (by decide) (by rw [c2, s8]; omega) (by rw [c2]; omega)
  generalize trim t (s + 8) (if label = 0 then 3 else 0) m1 13 = m2 at hm d1 d2 d3
  rw [c1, l12, hs] at a1
  rw [c2, l13, s8] at d1
  rw [l12] at a2
  rw [l13] at d2
  rw [c1] at a3
  rw [c2] at d3
  rw [Mem.word_eq, Mem.word_eq, l12, l13] at hm
  have eb : (m2.read 12).toNat = baseLength t.view (label ≠ 0) k := by rw [d2 12 (by decide), a1]; rfl
  have ee : (m2.read 13).toNat = endLength t.view (label ≠ 0) k := by
    rw [d1]
    unfold endLength
    by_cases x : decide (label ≠ 0) = true
    · rw [ite_eq_left x, ite_eq_left x]; rfl
    · rw [ite_eq_right x, ite_eq_right x]
  generalize m2.read 12 = base at eb hm
  generalize m2.read 13 = rest at ee hm
  have sb : baseLength t.view (label ≠ 0) k ≤ 11 := by
    unfold baseLength
    exact Nat.le_trans (trimmed_le _ _ _) (by split <;> omega)
  have se : endLength t.view (label ≠ 0) k ≤ 3 := by
    unfold endLength
    split
    · omega
    · exact trimmed_le _ _ _
  have tot : shortLength t.view (label ≠ 0) k ≤ 12 := by
    by_cases x : decide (label ≠ 0) = true
    · unfold shortLength endLength
      rw [ite_eq_left x, ite_eq_left rfl]; omega
    · have : baseLength t.view (label ≠ 0) k ≤ 8 := by
        unfold baseLength
        rw [ite_eq_right x]; exact trimmed_le _ _ _
      unfold shortLength
      split <;> omega
  have el : (base + if rest = 0 then 0 else 1 + rest).toNat =
      shortLength t.view (label ≠ 0) k := by
    unfold shortLength
    rw [← ee, ← eb]
    have z : rest = 0 ↔ rest.toNat = 0 := by rw [← UInt64.toNat_inj]; exact Iff.rfl
    by_cases x : rest.toNat = 0
    · rw [ite_eq_left (z.mpr x), ite_eq_left x, UInt64.add_zero]; rfl
    · rw [ite_eq_right (mt z.mp x), ite_eq_right x]
      have o : (1 + rest).toNat = 1 + rest.toNat := add_eq (by rw [UInt64.toNat_one]; omega)
      rw [add_eq (by omega), o]
  generalize (base + if rest = 0 then 0 else 1 + rest) = length at el hm
  have r9 : (Mem.put m2 9 length).read 9 = length := by simp
  have r9' : (Mem.put m2 9 length).read (9 : UInt64).toNat = length := by simp
  have c := fill_did (m := Mem.put m2 9 length) (count := 9) (to := 288) (hc := by decide)
    (f := fun i => Names.shortUnit t s base i) (by rw [r9', l288, el]; omega)
  rw [hm, r9'] at c
  have rc := c.rounds
  have row := c.row
  have co := c.others
  rw [el] at rc row co
  rw [l288] at row co
  rw [Mem.rounds_put] at rc
  refine ⟨?_, fun i hi => ?_, fun j hj => ?_, by split at a3 <;> split at d3 <;> simp_all <;> omega⟩
  · rw [co 9 (by omega), r9, el]
  · rw [row i hi]
    have ei : (UInt64.ofNat i).toNat = i := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [h.shortUnit eb (by omega) (by rw [ei]; exact hi) se, ei]
  · rw [co j (by omega), Mem.read_put, l9, ite_eq_right (by omega), d2 j (by omega),
      a2 j (by omega)]

/-! ## Entries -/

/-- A row of words as numbers. -/
noncomputable def row (m : Mem w) (start count : Nat) : List Nat :=
  (List.range count).map fun i => (m.read (start + i)).toNat

theorem row_eq {m : Mem w} {start : Nat} {count count' : Nat} {f : Nat → Nat} (h : count = count')
    (e : ∀ i < count', (m.read (start + i)).toNat = f i) :
    row m start count = (List.range count').map f := by
  subst h
  exact List.map_congr_left fun i hi => e i (List.mem_range.mp hi)

/-- The entry that the words tell of. -/
noncomputable def told (m : Mem w) : Entry where
  slot := (m.read 1).toNat
  attributes := (m.read 2).toNat
  first := (m.read 3).toNat
  size := (m.read 4).toNat
  created := (m.read 5).toNat
  written := (m.read 6).toNat
  read := (m.read 7).toNat
  long := row m 32 (m.read 8).toNat
  short := row m 288 (m.read 9).toNat

/-- What the words answer. -/
noncomputable def answer (m : Mem w) : Option Entry := if m.read 0 = 0 then some (told m) else none

theorem cluster_eq {a b wide : UInt64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y)
    (hx : x < 65536) (hy : y < 65536) :
    (a + if wide = 0 then 0 else b * 65536).toNat =
      x + if decide (wide ≠ 0) = true then y * 65536 else 0 := by
  subst ha hb
  by_cases c : wide = 0
  · simp [c]
  · rw [ite_eq_right c, ite_eq_left (by simp [c]), UInt64.toNat_add, UInt64.toNat_mul]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega

theorem entry_did (t : Input n) {wide label k : UInt64} (h : k.toNat < n.toNat / 32) (m : Mem w)
    (hw : 640 ≤ w.toNat) :
    answer (Names.entry t wide label k m) =
      some (Spec.Names.entry t.view (wide ≠ 0) (label ≠ 0) k.toNat) ∧
    (Names.entry t wide label k m).rounds ≤ m.rounds + 558 := by
  have v := slot_of h
  generalize hm : Names.entry t wide label k m = m'
  unfold Names.entry at hm
  dsimp only at hm
  generalize 32 * k = s at v hm
  have hf := cluster_eq (wide := wide) (v.half (t := t) (o := 26) (by decide))
    (v.half (t := t) (o := 20) (by decide)) (little_lt _ 2 _) (little_lt _ 2 _)
  have h1 := v.attributes (t := t)
  have h4 := v.word (t := t) (o := 28) (by decide)
  have h5 := v.word (t := t) (o := 14) (by decide)
  have h6 := v.word (t := t) (o := 22) (by decide)
  have h7 := v.half (t := t) (o := 18) (by decide)
  generalize (t.half (s + 26) + if wide = 0 then 0 else t.half (s + 20) * 65536) = e3 at hf hm
  generalize Names.attributes t s = e1 at h1 hm
  generalize t.word (s + 28) = e4 at h4 hm
  generalize t.word (s + 14) = e5 at h5 hm
  generalize t.word (s + 22) = e6 at h6 hm
  generalize t.half (s + 18) = e7 at h7 hm
  generalize hq : Mem.put (Mem.put (Mem.put (Mem.put (Mem.put (Mem.put (Mem.put (Mem.put m 0 0) 1 k)
    2 e1) 3 e3) 4 e4) 5 e5) 6 e6) 7 e7 = q at hm
  have q0 : q.read 0 = 0 := by subst hq; simp
  have q1 : q.read 1 = k := by subst hq; simp
  have q2 : q.read 2 = e1 := by subst hq; simp
  have q3 : q.read 3 = e3 := by subst hq; simp
  have q4 : q.read 4 = e4 := by subst hq; simp
  have q5 : q.read 5 = e5 := by subst hq; simp
  have q6 : q.read 6 = e6 := by subst hq; simp
  have q7 : q.read 7 = e7 := by subst hq; simp
  have qr : q.rounds = m.rounds := by subst hq; rfl
  have a := readLong_did t h q hw
  generalize readLong t k q = m1 at a hm
  have b := readShort_did t (label := label) v m1 hw
  rw [hm] at b
  have ra := a.rounds
  have rb := b.rounds
  have keep : ∀ j, j < 8 → m'.read j = q.read j := fun j hj => by
    rw [b.others j (by omega), a.others j (by omega)]
  have k8 : m'.read 8 = m1.read 8 := b.others 8 (by omega)
  have short : longLength t.view k.toNat ≤ 255 := by
    unfold longLength; dsimp only; split <;> omega
  refine ⟨?_, by omega⟩
  unfold answer
  rw [keep 0 (by decide), q0, ite_eq_left rfl]
  congr 1
  unfold told Spec.Names.entry
  rw [keep 1 (by decide), keep 2 (by decide), keep 3 (by decide), keep 4 (by decide),
    keep 5 (by decide), keep 6 (by decide), keep 7 (by decide), q1, q2, q3, q4, q5, q6, q7,
    h1, hf, h4, h5, h6, h7,
    row_eq (f := Spec.Names.unit t.view k.toNat) (k8 ▸ a.length) fun i hi => by rw [b.others (32 + i) (by omega)]; exact a.units i hi,
    row_eq b.length b.units]
  rfl

theorem next_did (t : Input n) (wide label k : UInt64) (m : Mem w) (hw : 640 ≤ w.toNat) :
    answer (Names.next t wide label k m) =
      Spec.Names.next t.view (wide ≠ 0) (label ≠ 0) k.toNat ∧
    (Names.next t wide label k m).rounds ≤ m.rounds + n.toNat / 32 + 558 := by
  have hn := n.toNat_lt
  generalize hm : Names.next t wide label k m = m'
  unfold Names.next at hm
  dsimp only at hm
  have l11 : (11 : UInt64).toNat = 11 := rfl
  have es : (n / 32).toNat = n.toNat / 32 := UInt64.toNat_div _ _
  have em : (if k < n / 32 then n / 32 - k else 0).toNat = n.toNat / 32 - k.toNat := by
    have c : k < n / 32 ↔ k.toNat < n.toNat / 32 := by rw [UInt64.lt_iff_toNat_lt, es]
    by_cases x : k.toNat < n.toNat / 32
    · rw [ite_eq_left (c.mpr x), sub_eq (by omega), es]
    · rw [ite_eq_right (mt c.mp x)]
      show 0 = _; omega
  have hk := k.toNat_lt
  have a := seek_did (m := m) (most := if k < n / 32 then n / 32 - k else 0) (x := k) (to := 11)
    (h := by decide) (p := fun k _ => t.at (32 * k) = 0 || Names.wanted t label (32 * k))
    (q := fun k => Spec.Names.ends t.view k || Spec.Names.wanted t.view (label ≠ 0) k)
    (by rw [em]; omega) (fun j _ _ _ hj => by
      rw [em] at hj
      have v := slot_of (k := j) (n := n) (by omega)
      have e : (t.at (32 * j) = 0) ↔ t.view.byte (32 * j.toNat) = 0 := by
        rw [LeanBoot.Core.at_zero, v.start]
      rw [v.wanted]
      unfold Spec.Names.ends
      simp only [e])
  generalize seek m (if k < n / 32 then n / 32 - k else 0) k 11 _ _ = m1 at hm a
  have f1 := a.found
  have ra := a.rounds
  rw [l11, em] at f1
  rw [em] at ra
  rw [Mem.word_eq, l11] at hm
  unfold Spec.Names.next Spec.Names.find
  dsimp only
  have z : t.view.size = n.toNat := rfl
  rw [z, ← f1]
  generalize m1.read 11 = j at hm
  have c1 : j < n / 32 ↔ j.toNat < n.toNat / 32 := by rw [UInt64.lt_iff_toNat_lt, es]
  by_cases c : j.toNat < n.toNat / 32
  · have v := slot_of c
    have e : (t.at (32 * j) = 0) ↔ t.view.byte (32 * j.toNat) = 0 := by
      rw [LeanBoot.Core.at_zero, v.start]
    by_cases d : t.view.byte (32 * j.toNat) = 0
    · rw [ite_eq_right (fun x => x.2 (e.mpr d))] at hm
      subst hm
      rw [ite_eq_right (by simp [Spec.Names.ends, d])]
      exact ⟨by simp [answer], by simp; omega⟩
    · rw [ite_eq_left ⟨c1.mpr c, mt e.mp d⟩] at hm
      rw [ite_eq_left ⟨c, by simp [Spec.Names.ends, d]⟩]
      have x := entry_did t (wide := wide) (label := label) c m1 hw
      rw [hm] at x
      exact ⟨x.1, by omega⟩
  · rw [ite_eq_right (fun x => c (c1.mp x.1))] at hm
    subst hm
    rw [ite_eq_right (fun x => c x.1)]
    exact ⟨by simp [answer], by simp; omega⟩

/-! ## Comparing -/

theorem far_eq (m : Mem w) {i : UInt64} (h : i.toNat < w.toNat) : far m i = m.read i.toNat := by
  unfold far
  rw [dite_eq_left (UInt64.lt_iff_toNat_lt.mpr h), Mem.get_eq]

theorem first_all {q : Nat → Bool} : ∀ {most x : Nat},
    first q most x = x + most ↔ ∀ i, x ≤ i → i < x + most → q i = false
  | 0, x => ⟨fun _ i h1 h2 => by omega, fun _ => rfl⟩
  | most + 1, x => by
    unfold first
    by_cases c : q x = true
    · rw [ite_eq_left c]
      refine ⟨fun h => by omega, fun h => ?_⟩
      rw [h x (Nat.le_refl _) (by omega)] at c; cases c
    · rw [ite_eq_right c, show x + (most + 1) = x + 1 + most by omega, first_all]
      refine ⟨fun h i h1 h2 => ?_, fun h i h1 h2 => h i (by omega) h2⟩
      by_cases e : i = x
      · rw [e]; exact Bool.eq_false_iff.mpr c
      · exact h i (by omega) h2

theorem compare_did {m : Mem w} {count at_ : UInt64} (hw : 640 ≤ w.toNat)
    (hc : count.toNat ≤ 255) (ha : at_.toNat ≤ 288) (h32 : 32 ≤ at_.toNat) :
    ((compare m count at_).read 11 = count ↔
      Spec.Names.alike (row m 320 count.toNat) (row m at_.toNat count.toNat) = true) ∧
    (∀ j, j ≠ 11 → (compare m count at_).read j = m.read j) ∧
    (compare m count at_).rounds ≤ m.rounds + count.toNat := by
  have l0 : (0 : UInt64).toNat = 0 := rfl
  have l11 : (11 : UInt64).toNat = 11 := rfl
  have l320 : (320 : UInt64).toNat = 320 := rfl
  have a := seek_did (m := m) (most := count) (x := 0) (to := 11) (h := by decide)
    (p := fun i m => Names.fold (far m (320 + i)) ≠ Names.fold (far m (at_ + i)))
    (q := fun i => Spec.Names.fold (m.read (320 + i)).toNat ≠
      Spec.Names.fold (m.read (at_.toNat + i)).toNat)
    (by rw [l0]; omega) (fun i m' hm _ hi => by
      rw [l0] at hi
      rw [l11] at hm
      have e1 : (320 + i).toNat = 320 + i.toNat := by rw [add_eq (by omega), l320]
      have e2 : (at_ + i).toNat = at_.toNat + i.toNat := add_eq (by omega)
      rw [far_eq _ (by omega), far_eq _ (by omega), e1, e2, hm _ (by omega), hm _ (by omega),
        ← fold_eq, ← fold_eq]
      simp only [ne_eq, UInt64.toNat_inj])
  refine ⟨?_, a.others, a.rounds⟩
  have f := a.found
  rw [l0] at f
  unfold compare
  rw [← UInt64.toNat_inj, show (seek m count 0 11 _ _).read 11 = (seek m count 0 11 _ _).read (11 : UInt64).toNat from
    rfl, f]
  have x := first_all (q := fun i => decide (Spec.Names.fold (m.read (320 + i)).toNat ≠
      Spec.Names.fold (m.read (at_.toNat + i)).toNat)) (most := count.toNat) (x := 0)
  rw [Nat.zero_add] at x
  rw [x]
  unfold Spec.Names.alike row
  rw [decide_eq_true_iff, List.map_map, List.map_map, List.map_inj_left]
  simp only [ne_eq, decide_eq_false_iff_not, Decidable.not_not, List.mem_range, Function.comp]
  exact ⟨fun h i hi => h i (Nat.zero_le _) hi, fun h i _ hi => h i hi⟩

theorem alike_length {a b : List Nat} (h : Spec.Names.alike a b = true) : a.length = b.length := by
  have := congrArg List.length (decide_eq_true_iff.mp h)
  simpa using this

theorem row_length (m : Mem w) (start count : Nat) : (row m start count).length = count := by
  simp [row]

theorem row_same {m m' : Mem w} {start : Nat} (count : Nat) (hs : 32 ≤ start)
    (h : ∀ j, 32 ≤ j → m'.read j = m.read j) : row m' start count = row m start count :=
  List.map_congr_left fun i _ => by rw [h _ (by omega)]

theorem same_did (count : UInt64) (m : Mem w) (hw : 640 ≤ w.toNat) :
    ((Names.same count m).read 10 = 1 ↔ count.toNat ≤ 255 ∧
      Spec.Names.same (row m 320 count.toNat) (row m 32 (m.read 8).toNat)
        (row m 288 (m.read 9).toNat) = true) ∧
    (Names.same count m).rounds ≤ m.rounds + 510 := by
  generalize hm : Names.same count m = m'
  unfold Names.same at hm
  dsimp only at hm
  generalize hq : Mem.put m 10 0 = q at hm
  have q8 : q.read 8 = m.read 8 := by subst hq; simp
  have q9 : q.read 9 = m.read 9 := by subst hq; simp
  have q10 : q.read 10 = 0 := by subst hq; simp
  have qr : q.rounds = m.rounds := by subst hq; rfl
  have qh : ∀ j, 32 ≤ j → q.read j = m.read j := fun j hj => by
    subst hq
    rw [Mem.read_put, ite_eq_right (by rw [show (10 : UInt64).toNat = 10 from rfl]; omega)]
  have c0 : (count = 0 ∨ 255 < count) ↔ (count.toNat = 0 ∨ 255 < count.toNat) := by
    rw [← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt]; exact Iff.rfl
  by_cases c : count.toNat = 0 ∨ 255 < count.toNat
  · rw [ite_eq_left (c0.mpr c)] at hm
    subst hm
    refine ⟨⟨fun h => (absurd (q10.symm.trans h) (by decide)), fun ⟨h1, h2⟩ => ?_⟩, by omega⟩
    have : count.toNat = 0 := by omega
    rw [this] at h2
    simp [Spec.Names.same, row] at h2
  rw [ite_eq_right (mt c0.mp c)] at hm
  have ne : row m 320 count.toNat ≠ [] := fun h => by
    have := row_length m 320 count.toNat
    rw [h] at this; simp at this; omega
  have goal : ∀ {P Q : Prop}, (P ↔ Spec.Names.alike (row m 320 count.toNat)
      (row m 32 (m.read 8).toNat) = true) → (Q ↔ Spec.Names.alike (row m 320 count.toNat)
      (row m 288 (m.read 9).toNat) = true) → (P ∨ Q ↔ count.toNat ≤ 255 ∧
      Spec.Names.same (row m 320 count.toNat) (row m 32 (m.read 8).toNat)
        (row m 288 (m.read 9).toNat) = true) := fun hp hq => by
    unfold Spec.Names.same
    rw [decide_eq_true_iff, hp, hq]
    exact ⟨fun h => ⟨by omega, ne, h⟩, fun h => h.2.2⟩
  -- One of the two comparisons, or none if the lengths differ.
  have one : ∀ (q : Mem w) (len at_ : UInt64), (∀ j, 32 ≤ j → q.read j = m.read j) →
      at_.toNat ≤ 288 → 32 ≤ at_.toNat →
      let r := if count = len then compare q count at_ else Mem.put q 11 256
      (r.read 11 = count ↔ Spec.Names.alike (row m 320 count.toNat)
        (row m at_.toNat len.toNat) = true) ∧
      (∀ j, j ≠ 11 → r.read j = q.read j) ∧ r.rounds ≤ q.rounds + 255 := by
    intro q len at_ hq h1 h2
    dsimp only
    by_cases e : count = len
    · subst e
      rw [ite_eq_left rfl]
      obtain ⟨x1, x2, x3⟩ := compare_did (m := q) (count := count) hw (by omega) h1 h2
      rw [row_same _ (by omega) hq, row_same _ h2 hq] at x1
      exact ⟨x1, x2, by omega⟩
    · rw [ite_eq_right e]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun j hj => ?_, by simp⟩
      · rw [Mem.read_put, ite_eq_left (by decide)] at h
        rw [← h] at c
        exact absurd (.inr (by decide)) c
      · have := alike_length h
        rw [row_length, row_length] at this
        exact absurd (UInt64.toNat_inj.mp this) e
      · exact (Mem.read_put _ _ _ _ _).trans (ite_eq_right hj)
  have p1 := one q (q.word 8) 32 qh (by decide) (by decide)
  dsimp only at p1
  generalize (if count = q.word 8 then compare q count 32 else Mem.put q 11 256) = r1 at hm p1
  obtain ⟨p1, p2, p3⟩ := p1
  rw [Mem.word_eq, show (8 : UInt64).toNat = 8 from rfl, q8,
    show (32 : UInt64).toNat = 32 from rfl] at p1
  have w1 : r1.word 11 = r1.read 11 := Mem.word_eq _ _ _
  rw [w1] at hm
  by_cases a : r1.read 11 = count
  · rw [ite_eq_left a] at hm
    subst hm
    refine ⟨?_, by simp; omega⟩
    rw [Mem.read_put, ite_eq_left (by decide)]
    exact ⟨fun _ => (goal p1 Iff.rfl).mp (.inl a), fun _ => rfl⟩
  rw [ite_eq_right a] at hm
  have p4 := one r1 (r1.word 9) 288
    (fun j hj => (p2 j (by omega)).trans (qh j hj)) (by decide) (by decide)
  dsimp only at p4
  generalize (if count = r1.word 9 then compare r1 count 288 else Mem.put r1 11 256) = r2 at hm p4
  obtain ⟨p4, p5, p6⟩ := p4
  rw [Mem.word_eq, show (9 : UInt64).toNat = 9 from rfl, p2 9 (by decide), q9,
    show (288 : UInt64).toNat = 288 from rfl] at p4
  have w2 : r2.word 11 = r2.read 11 := Mem.word_eq _ _ _
  rw [w2] at hm
  by_cases b : r2.read 11 = count
  · rw [ite_eq_left b] at hm
    subst hm
    refine ⟨?_, by simp; omega⟩
    rw [Mem.read_put, ite_eq_left (by decide)]
    exact ⟨fun _ => (goal Iff.rfl p4).mp (.inr b), fun _ => rfl⟩
  · rw [ite_eq_right b] at hm
    subst hm
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, by omega⟩
    · rw [p5 10 (by decide), p2 10 (by decide), q10] at h
      exact absurd h (by decide)
    · rcases (goal p1 p4).mpr h with x | x
      · exact absurd x a
      · exact absurd x b

/-! ## The linked calls -/

/-- How much memory a caller hands over. -/
structure Space extends Sizes where
  /-- There is room for the names. -/
  names : 640 ≤ words.toNat

/-- What is asked of a directory. -/
structure Ask where
  /-- Its bytes. -/
  byte : Nat → UInt8
  /-- Whether the volume is FAT32, if not 0. -/
  wide : UInt64
  /-- Whether the volume's label is looked for and not a file, if not 0. -/
  label : UInt64
  /-- The first slot to look at. -/
  start : UInt64
  /-- What the words held. -/
  earlier : Nat → UInt64

/-- The linked call `lean_boot_names_next` beside its specification. -/
noncomputable def finder : LeanBoot.Core Space Ask (Option Entry) where
  specification s i :=
    Spec.Names.next (bytes s.bytes.toNat i.byte) (i.wide ≠ 0) (i.label ≠ 0) i.start.toNat
  running s i := answer (nextCall s.bytes s.words i.wide i.label i.start (input s.bytes i.byte)
    (s.mem i.earlier))
  rounds s i := spent (nextCall s.bytes s.words i.wide i.label i.start (input s.bytes i.byte)
    (s.mem i.earlier))
  budget s := s.bytes.toNat / 32 + 558

theorem finder_kept : finder.Promise where
  equal s i := by
    have := (next_did (input s.bytes i.byte) i.wide i.label i.start (s.mem i.earlier) s.names).1
    rw [input_view] at this
    exact this
  bounded s i := by
    have := (next_did (input s.bytes i.byte) i.wide i.label i.start (s.mem i.earlier) s.names).2
    refine Nat.le_trans this ?_
    show 0 + _ + _ ≤ _
    rw [Nat.zero_add]; exact Nat.le_refl _

/-- The linked call `lean_boot_names_same` beside its specification. Its input is how long the
name is, and the words: the entry that was found last and the name. -/
noncomputable def comparer : LeanBoot.Core Space (UInt64 × (Nat → UInt64)) Bool where
  specification s i :=
    let m := s.mem i.2
    i.1.toNat ≤ 255 && Spec.Names.same (row m 320 i.1.toNat) (told m).long (told m).short
  running s i := (sameCall s.words i.1 (s.mem i.2)).read 10 = 1
  rounds s i := spent (sameCall s.words i.1 (s.mem i.2))
  budget _ := 510

theorem comparer_kept : comparer.Promise where
  equal s i := by
    have := (same_did i.1 (s.mem i.2) s.names).1
    show decide _ = (_ && _)
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true, decide_eq_true_iff]
    exact this
  bounded s i := by
    refine Nat.le_trans (same_did i.1 (s.mem i.2) s.names).2 ?_
    show 0 + _ ≤ _
    rw [Nat.zero_add]; exact Nat.le_refl _

end LeanBoot.Core.Names

-- SPDX-License-Identifier: MIT
import LeanBoot.Clock.Impl
import LeanBoot.Clock.Spec
import LeanBoot.Memory.Refinement
import LeanBoot.Promises.Spec

/-!
# The clock: dates and moments go together

Nothing in this part is about the running code. Every moment that the clock can count to has one valid
date, and `date` is it. `LeanBoot.Clock.Theorems` has the last steps to that.
-/

namespace LeanBoot.Spec.Clock

/-- The first `k` lengths together, from number `from_` on. -/
def before (length : Nat → Nat) (from_ k : Nat) : Nat := ((List.range k).map fun i => length (from_ + i)).sum

@[simp] theorem before_zero (length : Nat → Nat) (from_ : Nat) : before length from_ 0 = 0 := rfl

theorem before_succ (length : Nat → Nat) (from_ k : Nat) :
    before length from_ (k + 1) = before length from_ k + length (from_ + k) := by
  simp [before, List.range_succ]

theorem before_cons (length : Nat → Nat) (from_ k : Nat) :
    before length from_ (k + 1) = length from_ + before length (from_ + 1) k := by
  induction k with
  | zero => simp [before_succ]
  | succ k ih =>
    rw [before_succ, ih, before_succ, show from_ + (k + 1) = from_ + 1 + k by omega]; omega

theorem before_mono (length : Nat → Nat) (from_ : Nat) {k k' : Nat} (h : k ≤ k') :
    before length from_ k ≤ before length from_ k' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [before_succ]; omega

theorem off_right (length : Nat → Nat) : ∀ most from_ days, ∃ k ≤ most,
    (off length most from_ days).1 = from_ + k ∧
      before length from_ k + (off length most from_ days).2 = days ∧
      (k < most → (off length most from_ days).2 < length (from_ + k)) := by
  intro most
  induction most with
  | zero => intro from_ days; exact ⟨0, Nat.le_refl _, rfl, by simp [off], fun h => absurd h (by omega)⟩
  | succ most ih =>
    intro from_ days
    unfold off
    by_cases c : days < length from_
    · rw [ite_eq_left c]
      exact ⟨0, Nat.zero_le _, rfl, by simp, fun _ => c⟩
    · rw [ite_eq_right c]
      obtain ⟨k, h1, h2, h3, h4⟩ := ih (from_ + 1) (days - length from_)
      refine ⟨k + 1, by omega, by rw [h2]; omega, by rw [before_cons]; omega, fun h => ?_⟩
      rw [show from_ + (k + 1) = from_ + 1 + k by omega]; exact h4 (by omega)

theorem months_together (year : Nat) : before (monthDays year) 1 12 = yearDays year := by
  unfold yearDays
  cases c : leap year <;> simp [before, List.range, List.range.loop, monthDays, c]

theorem yearDays_le (year : Nat) : 365 ≤ yearDays year ∧ yearDays year ≤ 366 := by
  unfold yearDays; split <;> omega

theorem years_together : before yearDays 1970 137 = 50038 := by decide +kernel

/-- The parts of the date of a moment. -/
theorem date_parts {seconds : Nat} (h : seconds < 2 ^ 32) : ∃ y month rest, y < 137 ∧ month < 12 ∧
    rest < monthDays (1970 + y) (1 + month) ∧
    before yearDays 1970 y + (before (monthDays (1970 + y)) 1 month + rest) = seconds / 86400 ∧
    off yearDays 137 1970 (seconds / 86400) =
      (1970 + y, before (monthDays (1970 + y)) 1 month + rest) ∧
    off (monthDays (1970 + y)) 11 1 (before (monthDays (1970 + y)) 1 month + rest) = (1 + month, rest) := by
  obtain ⟨y, y1, y2, y3, y4⟩ := off_right yearDays 137 1970 (seconds / 86400)
  have y5 : y < 137 := by
    rcases Nat.lt_or_ge y 137 with c | c
    · exact c
    · have : y = 137 := by omega
      rw [this, years_together] at y3; omega
  have y6 := y4 y5
  generalize off yearDays 137 1970 (seconds / 86400) = r at y2 y3 y6
  obtain ⟨r1, r2⟩ := r
  dsimp only at y2 y3 y6
  subst y2
  obtain ⟨k, k1, k2, k3, k4⟩ := off_right (monthDays (1970 + y)) 11 1 r2
  have k5 : (off (monthDays (1970 + y)) 11 1 r2).2 < monthDays (1970 + y) (1 + k) := by
    rcases Nat.lt_or_ge k 11 with c | c
    · exact k4 c
    · have : k = 11 := by omega
      subst this
      have := months_together (1970 + y)
      rw [before_succ] at this; omega
  refine ⟨y, k, (off (monthDays (1970 + y)) 11 1 r2).2, y5, by omega, k5, by rw [k3]; exact y3,
    by rw [k3], ?_⟩
  rw [k3, ← k2]

theorem seconds_eq (d : Date) : d.seconds = (before yearDays 1970 (d.year - 1970) +
    before (monthDays d.year) 1 (d.month - 1) + (d.day - 1)) * 86400 + d.hour * 3600 + d.minute * 60 +
      d.second := rfl

/-- The clock counts too far for a later year. -/
theorem late {d : Date} (h : 2106 < d.year) : 2 ^ 32 ≤ d.seconds := by
  have := before_mono yearDays 1970 (show 137 ≤ d.year - 1970 by omega)
  rw [years_together] at this
  rw [seconds_eq]; omega

end LeanBoot.Spec.Clock

/-!
# The clock: the core keeps its promises
-/

namespace LeanBoot.Core.Clock

open LeanBoot.Spec.Clock (Date before)
open Mem (word put)

variable {w : UInt64} {m : Mem w}

theorem plus {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem less {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  have := a.toNat_lt; have := b.toNat_lt
  rw [UInt64.toNat_sub]; omega

/-! ## Lengths -/

theorem yearDays_eq (y : UInt64) : (yearDays y).toNat = Spec.Clock.yearDays y.toNat := by
  unfold yearDays Spec.Clock.yearDays Spec.Clock.leap
  have z : ∀ x : UInt64, x = 0 ↔ x.toNat = 0 := fun x => by rw [← UInt64.toNat_inj]; exact Iff.rfl
  have e : (decide (y % 4 = 0) && (y % 100 != 0 || y % 400 == 0)) = true ↔
      decide (y.toNat % 4 = 0 ∧ (y.toNat % 100 ≠ 0 ∨ y.toNat % 400 = 0)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, ne_eq, z,
      UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  by_cases c : decide (y.toNat % 4 = 0 ∧ (y.toNat % 100 ≠ 0 ∨ y.toNat % 400 = 0)) = true
  · rw [ite_eq_left c, ite_eq_left (e.mpr c)]; rfl
  · rw [ite_eq_right c, ite_eq_right (mt e.mp c)]; rfl

theorem monthDays_eq (y k : UInt64) : (monthDays y k).toNat = Spec.Clock.monthDays y.toNat k.toNat := by
  have e : ∀ x : UInt64, k = x ↔ k.toNat = x.toNat := fun x => by rw [UInt64.toNat_inj]
  have l := yearDays_eq y
  have b := Spec.Clock.yearDays_le y.toNat
  unfold monthDays Spec.Clock.monthDays
  by_cases c : k.toNat = 2
  · have : (yearDays y - 337).toNat = Spec.Clock.yearDays y.toNat - 337 := by
      rw [less (by rw [l]; exact Nat.le_trans (by decide) b.1), l]; rfl
    rw [ite_eq_left ((e 2).mpr c), ite_eq_left c, this]
    unfold Spec.Clock.yearDays
    split <;> rfl
  · rw [ite_eq_right (mt (e 2).mp c), ite_eq_right c]
    have q : (k = 4 ∨ k = 6 ∨ k = 9 ∨ k = 11) ↔
        (k.toNat = 4 ∨ k.toNat = 6 ∨ k.toNat = 9 ∨ k.toNat = 11) := by
      rw [e 4, e 6, e 9, e 11]; exact Iff.rfl
    by_cases d : k.toNat = 4 ∨ k.toNat = 6 ∨ k.toNat = 9 ∨ k.toNat = 11
    · rw [ite_eq_left (q.mpr d), ite_eq_left d]; rfl
    · rw [ite_eq_right (mt q.mp d), ite_eq_right d]; rfl

theorem monthDays_le (y k : Nat) : Spec.Clock.monthDays y k ≤ 31 := by
  unfold Spec.Clock.monthDays; repeat' split <;> try omega

/-! ## Loops -/

theorem off_did {length : UInt64 → UInt64} {f : Nat → Nat} (hf : ∀ x, (length x).toNat = f x.toNat)
    {most from_ : UInt64} (small : from_.toNat + most.toNat < 2 ^ 64) :
    ((off length most from_ m).read 8).toNat = (Spec.Clock.off f most.toNat from_.toNat (m.read 7).toNat).1 ∧
      ((off length most from_ m).read 7).toNat =
        (Spec.Clock.off f most.toNat from_.toNat (m.read 7).toNat).2 ∧
      (off length most from_ m).rounds ≤ m.rounds + most.toNat := by
  generalize hT : Spec.Clock.off f most.toNat from_.toNat (m.read 7).toNat = T
  unfold off
  refine loop_rule (P := fun left x m' => m'.read 8 = x ∧ x.toNat + left < 2 ^ 64 ∧
      Spec.Clock.off f left x.toNat (m'.read 7).toNat = T ∧ m'.rounds + left = m.rounds + most.toNat)
    (Q := fun m' => (m'.read 8).toNat = T.1 ∧ (m'.read 7).toNat = T.2 ∧
      m'.rounds ≤ m.rounds + most.toNat) ?_ ?_ ?_
  · rintro left x m' ⟨e8, lt, e, rs⟩
    have w7 : word m'.tick 7 = m'.read 7 := (Mem.word_eq ..).trans rfl
    rw [w7]
    have c : m'.read 7 < length x ↔ (m'.read 7).toNat < f x.toNat := by
      rw [UInt64.lt_iff_toNat_lt, hf]
    unfold Spec.Clock.off at e
    by_cases d : (m'.read 7).toNat < f x.toNat
    · rw [ite_eq_left (c.mpr d)]
      rw [ite_eq_left d] at e
      subst e
      exact ⟨congrArg UInt64.toNat e8, rfl, by rw [Mem.rounds_tick]; omega⟩
    · rw [ite_eq_right (mt c.mp d)]
      rw [ite_eq_right d] at e
      have x1 : (x + 1).toNat = x.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
      refine ⟨by rw [Mem.read_put]; exact ite_eq_left rfl, by omega, ?_,
        by rw [Mem.rounds_put, Mem.rounds_put, Mem.rounds_tick]; omega⟩
      have : (put (put m'.tick 7 (m'.read 7 - length x)) 8 (x + 1)).read 7 = m'.read 7 - length x := by
        rw [Mem.read_put]
        refine (ite_eq_right (by decide)).trans ?_
        rw [Mem.read_put]; exact ite_eq_left rfl
      rw [this, less (by rw [hf]; omega), hf, x1]; exact e
  · rintro x m' ⟨e8, lt, e, rs⟩
    subst e
    exact ⟨congrArg UInt64.toNat e8, rfl, by omega⟩
  · refine ⟨by rw [Mem.read_put]; exact ite_eq_left rfl, small, ?_, by rw [Mem.rounds_put]⟩
    have : (put m 8 from_).read 7 = m.read 7 := by rw [Mem.read_put]; exact ite_eq_right (by decide)
    rw [this]; exact hT

theorem on_did {length : UInt64 → UInt64} {f : Nat → Nat} (hf : ∀ x, (length x).toNat = f x.toNat)
    (le : ∀ x, f x ≤ 366) {most from_ : UInt64} (small : from_.toNat + most.toNat < 2 ^ 32)
    (days : (m.read 7).toNat ≤ 2 ^ 32) :
    ((on length most from_ m).read 7).toNat = (m.read 7).toNat + before f from_.toNat most.toNat ∧
      (∀ j, j ≠ 7 → (on length most from_ m).read j = m.read j) ∧
      (on length most from_ m).rounds = m.rounds + most.toNat := by
  have small_ : ∀ k, before f from_.toNat k ≤ 366 * k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => have := le (from_.toNat + k); rw [Spec.Clock.before_succ]; omega
  unfold on
  refine loop_rule (P := fun left x m' => ∃ k, x.toNat = from_.toNat + k ∧ k + left = most.toNat ∧
      (m'.read 7).toNat = (m.read 7).toNat + before f from_.toNat k ∧
      (∀ j, j ≠ 7 → m'.read j = m.read j) ∧ m'.rounds = m.rounds + k)
    (Q := fun m' => (m'.read 7).toNat = (m.read 7).toNat + before f from_.toNat most.toNat ∧
      (∀ j, j ≠ 7 → m'.read j = m.read j) ∧ m'.rounds = m.rounds + most.toNat) ?_ ?_ ?_
  · rintro left x m' ⟨k, hx, hk, e, o, rs⟩
    have w7 : word m'.tick 7 = m'.read 7 := (Mem.word_eq ..).trans rfl
    have x1 : (x + 1).toNat = x.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
    have := small_ k
    have := le x.toNat
    refine ⟨k + 1, by omega, by omega, ?_, fun j hj => ?_, by rw [Mem.rounds_put, Mem.rounds_tick]; omega⟩
    · rw [Mem.read_put]
      refine (congrArg UInt64.toNat (ite_eq_left rfl)).trans ?_
      rw [w7, plus (by rw [hf]; omega), hf, e, Spec.Clock.before_succ, hx]; omega
    · rw [Mem.read_put]; exact (ite_eq_right hj).trans (o j hj)
  · rintro x m' ⟨k, hx, hk, e, o, rs⟩
    have : k = most.toNat := by omega
    subst this
    exact ⟨e, o, rs⟩
  · exact ⟨0, rfl, Nat.zero_add _, rfl, fun _ _ => rfl, rfl⟩

/-! ## The calls -/

/-- The date in the words. -/
noncomputable def told (m : Mem w) : Date :=
  ⟨(m.read 1).toNat, (m.read 2).toNat, (m.read 3).toNat, (m.read 4).toNat, (m.read 5).toNat,
    (m.read 6).toNat⟩

theorem date_did (seconds : UInt64) (h : seconds.toNat < 2 ^ 32) (m : Mem w) :
    told (date seconds m) = Spec.Clock.date seconds.toNat ∧ (date seconds m).rounds ≤ m.rounds + 148 := by
  obtain ⟨y, k, r, h1, h2, h3, h4, h5, h6⟩ := Spec.Clock.date_parts h
  have w7 : ∀ m : Mem w, word m 7 = m.read 7 := fun m => Mem.word_eq ..
  have w8 : ∀ m : Mem w, word m 8 = m.read 8 := fun m => Mem.word_eq ..
  have days : (seconds / 86400).toNat = seconds.toNat / 86400 := by
    simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have a := off_did (m := put m 7 (seconds / 86400)) (length := yearDays) (f := Spec.Clock.yearDays)
    yearDays_eq (most := 137) (from_ := 1970) (by decide)
  have p7 : (put m 7 (seconds / 86400)).read 7 = seconds / 86400 := by
    rw [Mem.read_put]; exact ite_eq_left rfl
  rw [p7, days, show (137 : UInt64).toNat = 137 from rfl, show (1970 : UInt64).toNat = 1970 from rfl, h5,
    Mem.rounds_put] at a
  unfold date Spec.Clock.date
  dsimp only
  rw [h5]
  dsimp only
  rw [h6]
  unfold offYears
  generalize off yearDays 137 1970 (put m 7 (seconds / 86400)) = m1 at a
  obtain ⟨a1, a2, a3⟩ := a
  rw [w8]
  generalize m1.read 8 = year at a1
  have b := off_did (m := m1) (length := monthDays year) (f := Spec.Clock.monthDays year.toNat)
    (monthDays_eq year) (most := 11) (from_ := 1) (by decide)
  rw [a1, a2, show (11 : UInt64).toNat = 11 from rfl, show (1 : UInt64).toNat = 1 from rfl, h6] at b
  unfold offMonths
  generalize off (monthDays year) 11 1 m1 = m2 at b
  obtain ⟨b1, b2, b3⟩ := b
  rw [w8, w7]
  generalize m2.read 8 = month at b1
  generalize m2.read 7 = day at b2
  have := monthDays_le (1970 + y) (1 + k)
  have d1 : (day + 1).toNat = r + 1 := by rw [plus (by rw [UInt64.toNat_one]; omega), b2]; rfl
  generalize day + 1 = day' at d1
  dsimp only at *
  refine ⟨?_, by simp only [Mem.rounds_put]; omega⟩
  unfold told
  simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, reduceIte,
    Nat.reduceEqDiff, Date.mk.injEq, UInt64.toNat_div, UInt64.toNat_mod]
  exact ⟨a1, b1, d1, trivial, trivial, trivial⟩

theorem valid_eq (m : Mem w) : valid m = decide ((told m).valid = true ∧ (told m).year ≤ 2106) := by
  have wd : ∀ (i : UInt64) (h : i.toNat < 32), word m i h = m.read i.toNat := fun _ _ => Mem.word_eq ..
  unfold valid told Date.valid
  simp only [wd, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
    monthDays_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- What word 0 says after `lean_boot_clock_count`. -/
noncomputable def counted (m : Mem w) : Option Nat :=
  if (m.read 0).toNat < 2 ^ 32 then some (m.read 0).toNat else none

theorem counted_put (m : Mem w) (x : UInt64) :
    counted (put m 0 x) = if x.toNat < 2 ^ 32 then some x.toNat else none := by
  unfold counted
  have : (put m 0 x).read 0 = x := by rw [Mem.read_put]; exact ite_eq_left rfl
  rw [this]

theorem count_did (m : Mem w) : counted (count m) = Spec.Clock.count (told m) ∧
    (count m).rounds ≤ m.rounds + 148 := by
  have wd : ∀ (m : Mem w) (i : UInt64) (h : i.toNat < 32), word m i h = m.read i.toNat :=
    fun _ _ _ => Mem.word_eq ..
  unfold count
  rw [valid_eq]
  by_cases c : (told m).valid = true ∧ (told m).year ≤ 2106
  · rw [ite_eq_left (decide_eq_true c)]
    obtain ⟨c1, c2⟩ := c
    have v := c1
    simp only [Date.valid, decide_eq_true_eq] at v
    obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := v
    have day := monthDays_le (told m).year (told m).month
    have sec := Spec.Clock.seconds_eq (told m)
    unfold told at v1 v2 v3 v4 v5 v6 v7 v8 c2 day sec
    dsimp only at v1 v2 v3 v4 v5 v6 v7 v8 c2 day sec
    have p7 : (put m 7 0).read 7 = 0 := by rw [Mem.read_put]; exact ite_eq_left rfl
    have po : ∀ j, j ≠ 7 → (put m 7 0).read j = m.read j := fun j hj => by
      rw [Mem.read_put]; exact ite_eq_right hj
    have y0 : (m.read 1 - 1970).toNat = (m.read 1).toNat - 1970 := less v1
    have k0 : (m.read 2 - 1).toNat = (m.read 2).toNat - 1 := less v2
    have d0 : (m.read 3 - 1).toNat = (m.read 3).toNat - 1 := less v4
    obtain ⟨a1, a2, a3⟩ := on_did (m := put m 7 0) (length := yearDays) (f := Spec.Clock.yearDays)
      yearDays_eq (fun x => (Spec.Clock.yearDays_le x).2) (most := m.read 1 - 1970) (from_ := 1970)
      (by rw [y0, show (1970 : UInt64).toNat = 1970 from rfl]; omega) (by rw [p7]; decide)
    rw [p7, y0, show (1970 : UInt64).toNat = 1970 from rfl, show (0 : UInt64).toNat = 0 from rfl,
      Nat.zero_add] at a1
    rw [Mem.rounds_put, y0] at a3
    have top := Spec.Clock.before_mono Spec.Clock.yearDays 1970
      (show (m.read 1).toNat - 1970 ≤ 137 by omega)
    rw [Spec.Clock.years_together] at top
    dsimp only
    rw [show word m 1 = m.read 1 from wd .., show word m 2 = m.read 2 from wd ..]
    unfold onYears
    generalize on yearDays (m.read 1 - 1970) 1970 (put m 7 0) = m1 at a1 a2 a3
    obtain ⟨b1, b2, b3⟩ := on_did (m := m1) (length := monthDays (m.read 1))
      (f := Spec.Clock.monthDays (m.read 1).toNat) (monthDays_eq _)
      (fun x => Nat.le_trans (monthDays_le _ x) (by decide)) (most := m.read 2 - 1) (from_ := 1)
      (by rw [k0, UInt64.toNat_one]; omega) (by omega)
    rw [a1, k0, UInt64.toNat_one] at b1
    rw [k0, a3] at b3
    have top' := Spec.Clock.before_mono (Spec.Clock.monthDays (m.read 1).toNat) 1
      (show (m.read 2).toNat - 1 ≤ 12 by omega)
    rw [Spec.Clock.months_together] at top'
    have yl := (Spec.Clock.yearDays_le (m.read 1).toNat).2
    unfold onMonths
    generalize on (monthDays (m.read 1)) (m.read 2 - 1) 1 m1 = m2 at b1 b2 b3
    have o : ∀ j, j ≠ 7 → m2.read j = m.read j := fun j hj =>
      (b2 j hj).trans ((a2 j hj).trans (po j hj))
    rw [show word m2 7 = m2.read 7 from wd .., show word m2 3 = m2.read 3 from wd ..,
      show word m2 4 = m2.read 4 from wd .., show word m2 5 = m2.read 5 from wd ..,
      show word m2 6 = m2.read 6 from wd .., o 3 (by decide), o 4 (by decide), o 5 (by decide),
      o 6 (by decide)]
    generalize m2.read 7 = days at b1
    have total : ((days + (m.read 3 - 1)) * 86400 + m.read 4 * 3600 + m.read 5 * 60 + m.read 6).toNat =
        (told m).seconds := by
      unfold told
      rw [sec]
      simp only [UInt64.toNat_add, UInt64.toNat_mul, d0, b1, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod]
      omega
    generalize (days + (m.read 3 - 1)) * 86400 + m.read 4 * 3600 + m.read 5 * 60 + m.read 6 = x at total
    refine ⟨?_, by rw [Mem.rounds_put]; omega⟩
    rw [counted_put]
    unfold Spec.Clock.count
    rw [← total]
    have q : x < 4294967296 ↔ x.toNat < 2 ^ 32 := UInt64.lt_iff_toNat_lt
    by_cases d : x.toNat < 2 ^ 32
    · rw [ite_eq_left (q.mpr d), ite_eq_left d, ite_eq_left ⟨c1, d⟩]
    · rw [ite_eq_right (mt q.mp d), ite_eq_right (by decide),
        ite_eq_right (fun h => d h.2)]
  · rw [ite_eq_right (by simpa using c)]
    refine ⟨?_, by rw [Mem.rounds_put]; exact Nat.le_add_right _ _⟩
    rw [counted_put]
    unfold Spec.Clock.count
    refine (ite_eq_right (by decide)).trans (ite_eq_right fun h => c ⟨h.1, ?_⟩).symm
    rcases Nat.lt_or_ge 2106 (told m).year with l | l
    · exact absurd (Spec.Clock.late l) (by omega)
    · exact l

/-! ## Beside the specification -/

/-- The linked call `lean_boot_clock_date`. Its input is what the clock says, and what the words held
before. -/
noncomputable def reader : LeanBoot.Core Sizes (UInt64 × (Nat → UInt64)) Date where
  specification _ i := Spec.Clock.date (i.1.toNat % 2 ^ 32)
  running s i := told (dateCall s.words i.1 (s.mem i.2))
  rounds s i := spent (dateCall s.words i.1 (s.mem i.2))
  budget _ := 148

theorem reader_kept : reader.Promise := by
  have e : ∀ x : UInt64, (x % 4294967296).toNat = x.toNat % 2 ^ 32 := fun x => by
    rw [UInt64.toNat_mod]; rfl
  refine ⟨fun s i => ?_, fun s i => ?_⟩
  · have := (date_did (i.1 % 4294967296) (by rw [e]; exact Nat.mod_lt _ (by decide)) (s.mem i.2)).1
    rw [e] at this
    exact this
  · have := (date_did (i.1 % 4294967296) (by rw [e]; exact Nat.mod_lt _ (by decide)) (s.mem i.2)).2
    rw [show (s.mem i.2).rounds = 0 from Mem.rounds_holding .., Nat.zero_add] at this
    exact this

/-- The linked call `lean_boot_clock_count`. Its input is the words, which hold a date. -/
noncomputable def counter : LeanBoot.Core Sizes (Nat → UInt64) (Option Nat) where
  specification _ i := Spec.Clock.count
    ⟨(i 1).toNat, (i 2).toNat, (i 3).toNat, (i 4).toNat, (i 5).toNat, (i 6).toNat⟩
  running s i := counted (countCall s.words (s.mem i))
  rounds s i := spent (countCall s.words (s.mem i))
  budget _ := 148

theorem counter_kept : counter.Promise := by
  refine ⟨fun s i => ?_, fun s i => ?_⟩
  · have := (count_did (s.mem i)).1
    unfold told at this
    rw [s.mem_read i (by decide), s.mem_read i (by decide), s.mem_read i (by decide),
      s.mem_read i (by decide), s.mem_read i (by decide), s.mem_read i (by decide)] at this
    exact this
  · have := (count_did (s.mem i)).2
    rw [show (s.mem i).rounds = 0 from Mem.rounds_holding .., Nat.zero_add] at this
    exact this

end LeanBoot.Core.Clock

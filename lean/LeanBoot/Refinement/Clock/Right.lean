-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Clock

/-!
# The clock: dates and moments go together

Nothing here is about the running code. Every moment that the clock can count to has one valid date,
and `date` is it.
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

/-- A number of days is in one place only. -/
theorem before_unique {length : Nat → Nat} {from_ k k' r r' : Nat} (h : r < length (from_ + k))
    (h' : r' < length (from_ + k')) (e : before length from_ k + r = before length from_ k' + r') :
    k = k' ∧ r = r' := by
  have : k = k' := by
    rcases Nat.lt_trichotomy k k' with c | c | c
    · have := before_mono length from_ (show k + 1 ≤ k' from c)
      rw [before_succ] at this; omega
    · exact c
    · have := before_mono length from_ (show k' + 1 ≤ k from c)
      rw [before_succ] at this; omega
  subst this
  exact ⟨rfl, by omega⟩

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

theorem date_eq {seconds : Nat} (h : seconds < 2 ^ 32) : ∃ y month rest, y < 137 ∧ month < 12 ∧
    rest < monthDays (1970 + y) (1 + month) ∧
    before yearDays 1970 y + (before (monthDays (1970 + y)) 1 month + rest) = seconds / 86400 ∧
    date seconds = ⟨1970 + y, 1 + month, rest + 1, seconds % 86400 / 3600, seconds % 86400 / 60 % 60,
      seconds % 86400 % 60⟩ := by
  obtain ⟨y, k, r, h1, h2, h3, h4, h5, h6⟩ := date_parts h
  refine ⟨y, k, r, h1, h2, h3, h4, ?_⟩
  unfold date
  dsimp only
  rw [h5]
  dsimp only
  rw [h6]

theorem seconds_eq (d : Date) : d.seconds = (before yearDays 1970 (d.year - 1970) +
    before (monthDays d.year) 1 (d.month - 1) + (d.day - 1)) * 86400 + d.hour * 3600 + d.minute * 60 +
      d.second := rfl

/-- The date of a moment exists, and is that moment. -/
theorem date_right {seconds : Nat} (h : seconds < 2 ^ 32) :
    (date seconds).valid = true ∧ (date seconds).seconds = seconds := by
  obtain ⟨y, k, r, h1, h2, h3, h4, h5⟩ := date_eq h
  rw [seconds_eq, h5]
  dsimp only
  rw [show 1970 + y - 1970 = y by omega, show 1 + k - 1 = k by omega, Nat.add_sub_cancel]
  refine ⟨?_, by omega⟩
  simp only [Date.valid, decide_eq_true_eq]
  omega

/-- No other valid date is that moment. -/
theorem date_only {d : Date} (v : d.valid = true) (h : d.seconds < 2 ^ 32) : date d.seconds = d := by
  obtain ⟨y, k, r, h1, h2, h3, h4, h5⟩ := date_eq h
  simp only [Date.valid, decide_eq_true_eq] at v
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := v
  have e := seconds_eq d
  have days : d.seconds / 86400 = before yearDays 1970 (d.year - 1970) +
      (before (monthDays d.year) 1 (d.month - 1) + (d.day - 1)) := by omega
  rw [days] at h4
  have inside : ∀ y k r, k < 12 → r < monthDays y (1 + k) → before (monthDays y) 1 k + r < yearDays y := by
    intro y k r hk hr
    rw [← months_together y]
    have := before_mono (monthDays y) 1 (show k + 1 ≤ 12 from hk)
    rw [before_succ] at this; omega
  have m1 : 1 + (d.month - 1) = d.month := by omega
  have y1 : 1970 + (d.year - 1970) = d.year := by omega
  have a1 := inside (1970 + y) k r h2 h3
  have a2 := inside d.year (d.month - 1) (d.day - 1) (by omega) (by rw [m1]; omega)
  obtain ⟨b1, b2⟩ := before_unique a1 (by rw [y1]; exact a2) h4
  rw [b1, y1] at h3 b2 h5
  obtain ⟨c1, c2⟩ := before_unique h3 (by rw [m1]; omega) b2
  have q : d.seconds % 86400 = d.hour * 3600 + d.minute * 60 + d.second := by omega
  rw [h5, c1, c2, q, m1]
  clear h5 e days h4 h3 b2 a1 a2 c1 c2 q
  obtain ⟨dy, dm, dd, dh, di, ds⟩ := d
  dsimp only at *
  rw [Date.mk.injEq]
  exact ⟨rfl, rfl, by omega, by omega, by omega, by omega⟩

/-- The clock counts too far for a later year. -/
theorem late {d : Date} (h : 2106 < d.year) : 2 ^ 32 ≤ d.seconds := by
  have := before_mono yearDays 1970 (show 137 ≤ d.year - 1970 by omega)
  rw [years_together] at this
  rw [seconds_eq]; omega

/-- What the clock is set to is read back as the same date. -/
theorem count_date {d : Date} {seconds : Nat} (h : count d = some seconds) : date seconds = d := by
  unfold count at h
  split at h
  next c => cases h; exact date_only c.1 c.2
  next => cases h

end LeanBoot.Spec.Clock

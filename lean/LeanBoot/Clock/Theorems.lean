-- SPDX-License-Identifier: MIT
import LeanBoot.Clock.Refinement

/-!
# The clock: every moment has one date
-/

namespace LeanBoot.Spec.Clock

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

/-- What the clock is set to is read back as the same date. -/
theorem count_date {d : Date} {seconds : Nat} (h : count d = some seconds) : date seconds = d := by
  unfold count at h
  split at h
  next c => cases h; exact date_only c.1 c.2
  next => cases h

end LeanBoot.Spec.Clock

/-!
# The clock: two numbers of words
-/

namespace LeanBoot.Core.Clock

open LeanBoot.Spec.Clock (Date before)
open Mem (word put)

variable {w : UInt64} {m : Mem w}

theorem seven_eq : (7 : UInt64).toNat = 7 := rfl

theorem eight_eq : (8 : UInt64).toNat = 8 := rfl

end LeanBoot.Core.Clock

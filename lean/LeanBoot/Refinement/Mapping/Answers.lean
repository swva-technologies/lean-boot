-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Mapping.History

/-!
# Page mapping: what one call of the specification does
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping

variable {s : State} {room : Nat}

/-- What a call that is done has done. -/
def Right (s s1 : State) : Ask → Prop
  | .ram a n => ∀ p, (inside a n).1 ≤ p → p < (inside a n).2 → s1.access p = .data
  | .hide _ _ => True
  | .place a n => n ≠ 0 ∧ ∀ p, (touched a n).1 ≤ p → p < (touched a n).2 →
      s1.access p = .data ∧ ¬ (s.layout.first ≤ p ∧ p < s.layout.last)
  | .device a n least align => n ≠ 0 ∧ least ≤ n ∧ a % align = 0 ∧
      ∀ p, (touched a n).1 ≤ p → p < (touched a n).2 → s1.access p = .device
  | .divide _ _ => True
  | .permit a n use => a % 4096 = 0 ∧ ∀ p, a / 4096 ≤ p → p < a / 4096 + n → s1.access p = access use

/-- The pages that a call is about. -/
def About (s : State) (p : Nat) : Ask → Prop
  | .ram a n | .hide a n | .device a n _ _ => n ≠ 0 ∧ (touched a n).1 ≤ p ∧ p < (touched a n).2
  | .place _ _ => s.layout.first ≤ p ∧ p < s.layout.last
  | .divide _ _ => False
  | .permit a n _ => a % 4096 = 0 ∧ a / 4096 ≤ p ∧ p < a / 4096 + n

/-- What a call does to the use of pages. -/
structure Does (s : State) (ask : Ask) (x : State × Answer) : Prop where
  /-- The firmware stays where it is. -/
  layout : x.1.layout = s.layout
  /-- A refusal changes nothing. -/
  refused : x.2 ≠ .done → x.1.access = s.access
  /-- Other pages are as they were. -/
  others : ∀ p, ¬ About s p ask → x.1.access p = s.access p
  /-- It did what it says. -/
  right : x.2 = .done → Right s x.1 ask

theorem Does.same {ask : Ask} {x : State × Answer} (l : x.1.layout = s.layout)
    (h : x.1.access = s.access) (n : x.2 = .done → Right s x.1 ask) : Does s ask x :=
  ⟨l, fun _ => h, fun p _ => congrFun h p, n⟩

theorem Does.change {ask : Ask} {s0 : State} {first last : Nat} {a : Access}
    (e : s0.access = s.access) (l : s0.layout = s.layout)
    (about : ∀ p, first ≤ p → p < last → About s p ask)
    (right : ∀ s1 : State, (∀ p, s1.access p = if first ≤ p ∧ p < last then a else s.access p) →
      Right s s1 ask) : Does s ask (s0.change room first last a) := by
  obtain ⟨c1, -, -, -, c5⟩ := change_facts (room := room) s0 first last a
  rcases c5 with ⟨c5, c6⟩ | ⟨c5, c6⟩
  · rw [e] at c6
    exact ⟨c1.trans l, fun h => absurd c5 h, fun p h => by
      rw [c6, ite_eq_right fun c => h (about p c.1 c.2)], fun _ => right _ c6⟩
  · exact .same (c1.trans l) (c6.trans e) fun h => by rw [c5] at h; cases h

theorem step_does (g : s.stage ≠ .closed → s.layout.good = true) (ask : Ask) :
    Does s ask (step room s ask) := by
  cases ask with
  | ram a n =>
    unfold step
    dsimp only
    split
    next n0 =>
      exact .same rfl rfl fun _ p h1 h2 => by subst n0; unfold inside at h1 h2; dsimp only at *; omega
    next n0 =>
    split
    · exact .same rfl rfl nofun
    split
    · exact .same rfl rfl nofun
    split
    · exact .same rfl rfl nofun
    split
    · exact .same rfl rfl nofun
    refine .change rfl rfl (fun p h1 h2 => ⟨n0, ?_⟩) fun s1 h p h1 h2 => by rw [h, ite_eq_left ⟨h1, h2⟩]
    unfold inside at h1 h2; unfold touched; dsimp only at *; omega
  | hide a n =>
    unfold step
    dsimp only
    split
    · exact .same rfl rfl fun _ => trivial
    next n0 =>
    split
    · exact .same rfl rfl nofun
    split
    · exact .same rfl rfl nofun
    exact .change rfl rfl (fun p h1 h2 => ⟨n0, h1, by omega⟩) fun s1 h => trivial
  | place a n =>
    unfold step State.place
    dsimp only
    split
    · exact .same rfl rfl nofun
    next t =>
    have g := g fun h => t (.inr h)
    unfold Layout.good at g
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g
    split
    · exact .same rfl rfl nofun
    split
    · exact .same rfl rfl nofun
    next y =>
    split
    · exact .same rfl rfl nofun
    next z =>
    split
    rotate_left
    · exact .same rfl rfl nofun
    rw [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true, Bool.not_eq_false'] at z
    obtain ⟨z1, z2⟩ := z
    unfold meet at z1
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at z1
    refine ⟨rfl, fun h => absurd rfl h, fun p h => ?_, fun _ => ⟨by omega, fun p h1 h2 => ?_⟩⟩
    · unfold About at h
      simp only [State.fill]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · refine ⟨?_, by omega⟩
      simp only [State.fill]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact of_decide_eq_true (every_iff.mp z2 p h1 h2)
  | device a n least align =>
    unfold step
    dsimp only
    split
    · exact .same rfl rfl nofun
    split
    next f => exact .same rfl rfl fun h => absurd h f
    next f =>
    split
    · exact .same rfl rfl nofun
    have f := Classical.not_not.mp f
    unfold State.fit at f
    split at f
    · cases f
    next n1 =>
    exact .change rfl rfl (fun p h1 h2 => ⟨by omega, h1, h2⟩) fun s1 h =>
      ⟨by omega, by omega, by omega, fun p h1 h2 => by rw [h, ite_eq_left ⟨h1, h2⟩]⟩
  | divide a n =>
    unfold step
    dsimp only
    split
    · exact .same rfl rfl nofun
    split
    · exact .same rfl rfl nofun
    · exact .same rfl rfl fun _ => trivial
  | permit a n use =>
    unfold step
    dsimp only
    split
    · exact .same rfl rfl nofun
    split
    · exact .same rfl rfl nofun
    next f =>
    rw [Bool.not_eq_true, Bool.not_eq_false'] at f
    unfold State.programs at f
    simp only [Bool.and_eq_true, decide_eq_true_eq] at f
    exact .change rfl rfl (fun p h1 h2 => ⟨f.1.1.1.1, h1, h2⟩) fun s1 h =>
      ⟨f.1.1.1.1, fun p h1 h2 => by rw [h, ite_eq_left ⟨h1, h2⟩]⟩

/-- There is a table left for what was divided. -/
theorem permit_fits {a n : Nat} {use : Use} (c1 : Cut (whole s.regions) (a / 4096))
    (c2 : Cut (whole s.regions) (a / 4096 + n)) : (step room s (.permit a n use)).2 ≠ .full := by
  unfold step
  dsimp only
  split
  · nofun
  split
  · nofun
  unfold State.change
  dsimp only
  split
  · nofun
  have : cuts room s.regions [a / 4096, a / 4096 + n] = (s.regions, true) := by
    simp only [cuts, cut_again c1, cut_again c2, ite_true]
  rw [this, ite_eq_left rfl]; nofun

end LeanBoot.Core.Mapping

-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Hii.Numbers

/-!
# What the specification of packages of strings says

These are facts about the specification alone. The promises are made of them.
-/

namespace LeanBoot.Core.Hii

open LeanBoot.Hii (Ends)
open LeanBoot.Spec.Hii (Block Walk walk texts Named Text follow)

/-! ## Texts -/

/-- More turns than bytes change nothing. -/
theorem texts_turns {b : Bytes} {stop wide also : Nat} (hw : 0 < wide) : ∀ {turns count place e turns' : Nat},
    texts b stop wide also turns count place = some e → e - place < turns' →
      texts b stop wide also turns' count place = some e := by
  intro turns
  induction turns with
  | zero => intro count place e turns' h; cases h
  | succ turns ih =>
    intro count place e turns' h lt
    obtain ⟨more, rfl⟩ : ∃ k, turns' = k + 1 := ⟨turns' - 1, by omega⟩
    rw [texts_succ] at h ⊢
    split at h
    next z => rw [ite_eq_left z]; exact h
    next z =>
    rw [ite_eq_right z]
    split at h
    next => cases h
    next c =>
    rw [ite_eq_right c]
    split at h
    next d =>
      rw [ite_eq_left d]
      have := texts_some h
      exact ih h (by omega)
    next d =>
      rw [ite_eq_right d]
      have := (texts_some h).2.2 z
      exact ih h (by omega)

/-- Passing some texts and then others is passing all of them. -/
theorem texts_split {b : Bytes} {stop wide also c : Nat} (hw : 0 < wide) : ∀ {turns a place e : Nat},
    texts b stop wide also turns (a + c) place = some e → ∃ s, place ≤ s ∧ s ≤ e ∧
      texts b stop wide also turns a place = some s ∧
      ∀ turns', e - s < turns' → texts b stop wide also turns' c s = some e := by
  intro turns
  induction turns with
  | zero => intro a place e h; cases h
  | succ turns ih =>
    intro a place e h
    by_cases z : a = 0
    · subst z
      rw [Nat.zero_add] at h
      exact ⟨place, Nat.le_refl _, (texts_some h).1, by rw [texts_succ, ite_eq_left rfl],
        fun _ lt => texts_turns hw h lt⟩
    rw [texts_succ, ite_eq_right (by omega)] at h
    split at h
    next => cases h
    next d =>
    split at h
    next g =>
      rw [show a + c - 1 = a - 1 + c by omega] at h
      obtain ⟨s, h1, h2, h3, h4⟩ := ih h
      exact ⟨s, by omega, h2, by rw [texts_succ, ite_eq_right z, ite_eq_right d, ite_eq_left g]; exact h3, h4⟩
    next g =>
      obtain ⟨s, h1, h2, h3, h4⟩ := ih h
      exact ⟨s, by omega, h2, by rw [texts_succ, ite_eq_right z, ite_eq_right d, ite_eq_right g]; exact h3, h4⟩

/-- Where one text ends. -/
theorem texts_one {b : Bytes} {stop wide also : Nat} : ∀ {turns place e : Nat},
    texts b stop wide also turns 1 place = some e → e ≤ stop ∧ ∃ k, e = place + wide * (k + 1) ∧
      (b.little (place + wide * k) wide = 0 ∨ b.little (place + wide * k) wide = also) ∧
      ∀ i < k, b.little (place + wide * i) wide ≠ 0 ∧ b.little (place + wide * i) wide ≠ also := by
  intro turns
  induction turns with
  | zero => intro place e h; cases h
  | succ turns ih =>
    intro place e h
    rw [texts_succ, ite_eq_right (by decide)] at h
    split at h
    next => cases h
    next d =>
    split at h
    next g =>
      have := (texts_some h).2.1 rfl
      exact ⟨by omega, 0, by rw [this, Nat.zero_add, Nat.mul_one], by rw [Nat.mul_zero, Nat.add_zero]; exact g,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    next g =>
      obtain ⟨h1, k, h2, h3, h4⟩ := ih h
      have shift : ∀ j, place + wide * (j + 1) = place + wide + wide * j := fun j => by
        rw [Nat.mul_succ]; omega
      refine ⟨h1, k + 1, by rw [h2, shift], by rw [shift]; exact h3, fun i hi => ?_⟩
      cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero]; exact ⟨fun z => g (.inl z), fun z => g (.inr z)⟩
      | succ i => rw [shift]; exact h4 i (by omega)

theorem ends_right {b : Bytes} {stop wide place e : Nat} (hw : wide = 1 ∨ wide = 2) (hs : stop ≤ b.size)
    (h : Spec.Hii.after b stop wide 0 1 place = some e) : Ends b wide place e := by
  obtain ⟨h1, k, h2, h3, h4⟩ := texts_one h
  exact ⟨hw, by omega, k, h2, h3.elim id id, fun i hi => (h4 i hi).1⟩

/-! ## Blocks -/

/-- What is true of a block that can be read, and that its texts can be. -/
theorem block_right {b : Bytes} {stop place : Nat} (h : 2 ≤ (Spec.Hii.block b stop place).kind) :
    let c := Spec.Hii.block b stop place
    Sound c stop place ∧ (c.kind = 2 → Spec.Hii.after b stop c.wide 0 c.count c.start = some c.next) := by
  have eq := block_eq b stop place
  dsimp only
  generalize Spec.Hii.block b stop place = c at h eq
  generalize hh : Spec.Hii.head b stop place = g at eq
  dsimp only at eq
  by_cases k : g.kind < 2
  · rw [ite_eq_left k] at eq; subst eq; omega
  rw [ite_eq_right k] at eq
  have sa := head_sane b (stop := stop) (place := place) (by rw [hh]; omega)
  rw [hh] at sa
  split at eq
  next => subst eq; exact absurd h (by decide)
  next e he =>
    have te := texts_some he
    generalize hn : (if g.kind = 2 then e else g.next) = nx at eq
    by_cases lt : stop < nx
    · rw [ite_eq_left lt] at eq; subst eq; exact absurd h (by decide)
    rw [ite_eq_right lt] at eq
    subst eq
    dsimp only
    have st := sa.starts
    have each := sa.each
    have after := sa.next
    refine ⟨⟨?_, g, sa, rfl, fun n => ?_⟩, fun n => ?_⟩
    · dsimp only
      split at hn <;> omega
    · dsimp only; rw [← hn, ite_eq_right n]
    · obtain ⟨e1, e2, e3⟩ := each n
      rw [ite_eq_left n] at hn
      rw [← hn, ← e1, ← e3]; exact he

theorem block_end {b : Bytes} {stop place : Nat} (h : (Spec.Hii.block b stop place).kind = 1) :
    place < stop ∧ b.little place 1 = 0 := by
  have eq := block_eq b stop place
  generalize Spec.Hii.block b stop place = c at h eq
  dsimp only at eq
  by_cases k : (Spec.Hii.head b stop place).kind < 2
  · rw [ite_eq_left k] at eq
    subst eq
    by_cases c0 : stop ≤ place
    · unfold Spec.Hii.head at h; dsimp only at h; rw [ite_eq_left c0] at h; cases h
    by_cases c1 : b.little place 1 = 0
    · exact ⟨by omega, c1⟩
    exfalso
    unfold Spec.Hii.head Spec.Hii.textual Spec.Hii.extended Spec.Hii.wrong at h
    dsimp only at h
    rw [ite_eq_right c0, ite_eq_right c1] at h
    repeat' split at h
    all_goals cases h
  · rw [ite_eq_right k] at eq
    split at eq
    next => subst eq; cases h
    next =>
      generalize (if (Spec.Hii.head b stop place).kind = 2 then _ else (Spec.Hii.head b stop place).next) = nx at eq
      by_cases lt : stop < nx
      · rw [ite_eq_left lt] at eq; subst eq; cases h
      · rw [ite_eq_right lt] at eq; subst eq; dsimp only at h; omega

/-! ## Walks -/

/-- What is true at the end of all the blocks. -/
theorem walk_end {b : Bytes} {stop number fonts : Nat} : ∀ {turns place first top : Nat},
    (walk b stop number fonts turns place first top).kind = 1 → first ≤ 0x10000 → top < 256 →
      let a := walk b stop number fonts turns place first top
      first ≤ a.first ∧ a.first ≤ 0x10000 ∧ a.top < 256 ∧ a.place < stop ∧ b.little a.place 1 = 0 := by
  intro turns
  induction turns with
  | zero => intro place first top h; cases h
  | succ turns ih =>
    intro place first top h f1 f2
    dsimp only
    rw [walk_succ] at h ⊢
    split at h
    next => cases h
    next c0 =>
    rw [ite_eq_right c0]
    split at h
    next c1 => rw [ite_eq_left c1]; exact ⟨Nat.le_refl _, f1, f2, block_end c1⟩
    next c1 =>
    rw [ite_eq_right c1]
    split at h
    next => cases h
    next c2 =>
    rw [ite_eq_right c2]
    split at h
    next => cases h
    next c3 =>
      rw [ite_eq_right c3]
      obtain ⟨⟨-, g, sa, e, -⟩, -⟩ := block_right (b := b) (stop := stop) (place := place) (by omega)
      have ft : (Spec.Hii.block b stop place).font < 256 := by rw [e]; exact sa.font
      have := ih h (by omega) (by split <;> omega)
      exact ⟨by omega, this.2⟩

theorem walk_least {b : Bytes} {stop number fonts : Nat} : ∀ {turns place first top : Nat},
    (walk b stop number fonts turns place first top).kind ≠ 0 →
      first ≤ (walk b stop number fonts turns place first top).first := by
  intro turns
  induction turns with
  | zero => intro place first top h; exact absurd rfl h
  | succ turns ih =>
    intro place first top h
    rw [walk_succ] at h ⊢
    split at h
    next => exact absurd rfl h
    next c0 =>
    rw [ite_eq_right c0]
    split at h
    next c1 => rw [ite_eq_left c1]; exact Nat.le_refl _
    next c1 =>
    rw [ite_eq_right c1]
    split at h
    next => exact absurd rfl h
    next c2 =>
    rw [ite_eq_right c2]
    split at h
    next c3 => rw [ite_eq_left c3]; exact Nat.le_refl _
    next c3 => rw [ite_eq_right c3]; exact Nat.le_trans (Nat.le_add_right _ _) (ih h)

/-- A walk that looks for a number finds it if it is one of those that a walk to the end passes, and
only then. -/
theorem walk_number {b : Bytes} {stop number : Nat} : ∀ {turns place first top top' : Nat}, 1 ≤ first →
    (walk b stop 0 0 turns place first top).kind = 1 →
      ((walk b stop number 0 turns place first top').kind = 2 ↔
        first ≤ number ∧ number < (walk b stop 0 0 turns place first top).first) := by
  intro turns
  induction turns with
  | zero => intro place first top top' _ h; cases h
  | succ turns ih =>
    intro place first top top' one h
    rw [walk_succ] at h ⊢
    rw [walk_succ]
    split at h
    next => cases h
    next c0 =>
    rw [ite_eq_right c0, ite_eq_right c0]
    split at h
    next c1 =>
      rw [ite_eq_left c1, ite_eq_left c1]
      exact ⟨fun g => absurd (show 1 = 2 from g) (by decide), fun g => absurd g (by dsimp only; omega)⟩
    next c1 =>
    rw [ite_eq_right c1, ite_eq_right c1]
    split at h
    next => cases h
    next c2 =>
    rw [ite_eq_right c2, ite_eq_right c2]
    split at h
    next => cases h
    next c3 =>
      rw [ite_eq_right c3]
      have it := @ih (Spec.Hii.block b stop place).next (first + (Spec.Hii.block b stop place).count) _
        (if (Spec.Hii.block b stop place).kind = 5 ∧ top' < (Spec.Hii.block b stop place).font then
          (Spec.Hii.block b stop place).font else top') (by omega) h
      have least := walk_least (by rw [h]; decide)
      by_cases c4 : 0 = 1 ∧ (Spec.Hii.block b stop place).kind = 5 ∨
          first ≤ number ∧ number < first + (Spec.Hii.block b stop place).count
      · rw [ite_eq_left c4]
        exact ⟨fun _ => by omega, fun _ => rfl⟩
      · rw [ite_eq_right c4, it]
        omega

end LeanBoot.Core.Hii

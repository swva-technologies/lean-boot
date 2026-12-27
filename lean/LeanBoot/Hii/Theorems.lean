-- SPDX-License-Identifier: MIT
import LeanBoot.Hii.Refinement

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

/-!
# Numbers and their strings, by the specification

A number can stand for the string of another one, and that for a third. No number below 65,536 needs
more steps than there are numbers, or its string would never be reached.
-/

namespace LeanBoot.Core.Hii

open LeanBoot.Hii (Ends)
open LeanBoot.Spec.Hii (Block Walk walk texts Named Text follow)

/-- A number that is found is below 65,536, with all of its block. -/
theorem walk_room {b : Bytes} {stop number fonts : Nat} : ∀ {turns place first top : Nat},
    (walk b stop number fonts turns place first top).kind = 2 →
      (walk b stop number fonts turns place first top).first +
        (walk b stop number fonts turns place first top).found.count ≤ 0x10000 := by
  intro turns
  induction turns with
  | zero => intro place first top h; cases h
  | succ turns ih =>
    intro place first top h
    rw [walk_succ] at h ⊢
    split at h
    next => cases h
    next c0 =>
    rw [ite_eq_right c0]
    split at h
    next => cases h
    next c1 =>
    rw [ite_eq_right c1]
    split at h
    next => cases h
    next c2 =>
    rw [ite_eq_right c2]
    split at h
    next c3 => rw [ite_eq_left c3]; dsimp only; omega
    next c3 => rw [ite_eq_right c3]; exact ih h

/-- The end of the blocks has no numbers, and neither has a wrong one. -/
theorem head_none {b : Bytes} {stop place : Nat} (h : (Spec.Hii.head b stop place).kind < 2) :
    (Spec.Hii.head b stop place).count = 0 := by
  generalize hc : Spec.Hii.head b stop place = c at h
  unfold Spec.Hii.head at hc
  dsimp only at hc
  have ex : ∀ {place head length : Nat}, (Spec.Hii.extended b stop place head length).count = 0 := by
    intro place head length
    unfold Spec.Hii.extended
    repeat' split
    all_goals rfl
  repeat' split at hc
  all_goals subst hc
  all_goals first
    | rfl
    | exact ex
    | exact absurd h (Nat.lt_irrefl 2)
    | exact absurd h (by dsimp only; omega)

/-- What is known of a number that stands for something. -/
structure Known (b : Bytes) (number : Nat) (a : Named) : Prop where
  /-- It is one of its block. -/
  among : 1 ≤ a.first ∧ a.first ≤ number ∧ number < a.first + a.found.count ∧
    a.first + a.found.count ≤ 0x10000
  /-- The block can be read. -/
  sound : Sound a.found b.size a.place
  /-- Its text, if it has one. -/
  text : a.found.kind = 2 → a.place < a.start ∧ a.end_ ≤ a.found.next ∧
    Ends b a.found.wide a.start a.end_

theorem named_known {b : Bytes} {number : Nat}
    (h : (Spec.Hii.go b b.size number 0 (Spec.Hii.blocks b 0)).kind = 2) :
    ∃ a, Spec.Hii.named b number = some a ∧ Known b number a := by
  have f : let a := Spec.Hii.go b b.size number 0 (Spec.Hii.blocks b 0)
      1 ≤ a.first ∧ a.found = Spec.Hii.block b b.size a.place ∧ (0 = 1 ∧ a.found.kind = 5 ∨
        a.first ≤ number ∧ number < a.first + a.found.count) := walk_found h
  have r : let a := Spec.Hii.go b b.size number 0 (Spec.Hii.blocks b 0)
      a.first + a.found.count ≤ 0x10000 := walk_room h
  unfold Spec.Hii.named
  dsimp only at f r ⊢
  rw [ite_eq_left h]
  generalize Spec.Hii.go b b.size number 0 (Spec.Hii.blocks b 0) = w at f r
  obtain ⟨f1, f2, f3⟩ := f
  have f3 := f3.resolve_left (fun g => absurd g.1 (by decide))
  have two : 2 ≤ (Spec.Hii.block b b.size w.place).kind := by
    have := block_eq b b.size w.place
    apply Classical.byContradiction
    intro g
    rw [f2] at f3
    have c0 : (Spec.Hii.block b b.size w.place).count = 0 := by
      generalize Spec.Hii.block b b.size w.place = c at this g
      by_cases k : (Spec.Hii.head b b.size w.place).kind < 2
      · rw [ite_eq_left k] at this
        rw [this]
        exact head_none k
      · rw [ite_eq_right k] at this
        split at this
        next => rw [this]; rfl
        next =>
          generalize (if (Spec.Hii.head b b.size w.place).kind = 2 then _ else
            (Spec.Hii.head b b.size w.place).next) = nx at this
          by_cases lt : b.size < nx
          · rw [ite_eq_left lt] at this; rw [this]; rfl
          · rw [ite_eq_right lt] at this; rw [this] at g; exact absurd g (by dsimp only; omega)
    omega
  obtain ⟨so, te⟩ := block_right two
  rw [← f2] at so te
  by_cases k : w.found.kind = 2
  case neg =>
    rw [ite_eq_right k]
    exact ⟨_, rfl, ⟨f1, f3.1, f3.2, r⟩, so, fun g => absurd g k⟩
  rw [ite_eq_left k]
  have wd := so.start.2.1
  have st := so.head
  have te := te k
  unfold Spec.Hii.after at te
  rw [show w.found.count = (number - w.first) + (1 + (w.found.count - (number - w.first) - 1)) by omega] at te
  obtain ⟨s, s1, s2, s3, s4⟩ := texts_split (by omega) te
  obtain ⟨e, e1, e2, e3, -⟩ := texts_split (by omega) (s4 (b.size - s + 2) (by have := so.next; omega))
  have a1 : Spec.Hii.after b b.size w.found.wide 0 (number - w.first) w.found.start = some s := s3
  have a2 : Spec.Hii.after b b.size w.found.wide 0 1 s = some e := e3
  rw [a1]
  dsimp only
  rw [a2]
  refine ⟨_, rfl, ⟨f1, f3.1, f3.2, r⟩, so, fun _ => ⟨?_, e2, ends_right wd (Nat.le_refl _) a2⟩⟩
  obtain ⟨g, sa, e, -⟩ := st
  have := sa.starts
  rw [e] at s1
  dsimp only at s1 ⊢
  omega

theorem named_right {b : Bytes} {number : Nat} {a : Named} (h : Spec.Hii.named b number = some a) :
    Known b number a := by
  by_cases k : (Spec.Hii.go b b.size number 0 (Spec.Hii.blocks b 0)).kind = 2
  · obtain ⟨a', e, r⟩ := named_known k
    rw [h] at e; cases e; exact r
  · unfold Spec.Hii.named at h
    dsimp only at h
    rw [ite_eq_right k] at h; cases h

/-! ## The way to a string -/

theorem follow_more {b : Bytes} {s : Text} : ∀ {turns number : Nat}, follow b turns number = some s →
    follow b (turns + 1) number = some s := by
  intro turns
  induction turns with
  | zero => intro number h; cases h
  | succ turns ih =>
    intro number h
    rw [follow_succ] at h ⊢
    split at h
    next => cases h
    next a e =>
    split at h
    next k => rw [ite_eq_left k]; exact h
    next k =>
    split at h
    next k' => rw [ite_eq_right k, ite_eq_left k']; exact ih h
    next => cases h

theorem follow_most {b : Bytes} {s : Text} {number turns : Nat} : ∀ {more : Nat},
    follow b turns number = some s → follow b (turns + more) number = some s
  | 0, h => h
  | more + 1, h => follow_more (follow_most (more := more) h)

/-- A string that is reached with some turns, and not with fewer, is reached by as many numbers. -/
theorem follow_way {b : Bytes} {s : Text} : ∀ {turns number : Nat}, follow b (turns + 1) number = some s →
    follow b turns number = none → ∃ l : List Nat, l.length = turns + 1 ∧ l.Nodup ∧
      ∀ x ∈ l, x ∈ List.range' 1 65535 ∧ follow b (turns + 1) x = some s ∧
        (x = number ∨ follow b turns x = some s) := by
  intro turns
  induction turns with
  | zero =>
    intro number h _
    refine ⟨[number], rfl, by simp, fun x hx => ?_⟩
    cases List.mem_singleton.mp hx
    refine ⟨?_, h, .inl rfl⟩
    rw [follow_succ] at h
    split at h
    next => cases h
    next a e => have := (named_right e).among; exact List.mem_range'_1.mpr (by omega)
  | succ turns ih =>
    intro number h no
    have h' := h
    rw [follow_succ] at h' no
    split at h'
    next => cases h'
    next a e =>
    rw [e] at no
    dsimp only at no
    have am := (named_right e).among
    split at h'
    next k => rw [ite_eq_left k] at no; cases no
    next k =>
    rw [ite_eq_right k] at no
    split at h'
    next k' =>
      rw [ite_eq_left k'] at no
      obtain ⟨l, l1, l2, l3⟩ := ih h' no
      refine ⟨number :: l, by rw [List.length_cons, l1], List.nodup_cons.mpr ⟨fun g => ?_, l2⟩, fun x hx => ?_⟩
      · have := (l3 number g).2.1
        rw [follow_succ, e] at this
        dsimp only at this
        rw [ite_eq_right k, ite_eq_left k', no] at this
        cases this
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨List.mem_range'_1.mpr (by omega), h, .inl rfl⟩
        · obtain ⟨g1, g2, -⟩ := l3 x hx
          exact ⟨g1, follow_more g2, .inr g2⟩
    next => cases h'

/-- One turn less than there are numbers is enough. -/
theorem follow_enough {b : Bytes} {number : Nat} : follow b 65535 number = follow b 0x10000 number := by
  cases h : follow b 0x10000 number with
  | none =>
    cases g : follow b 65535 number with
    | none => rfl
    | some s => rw [follow_more g] at h; cases h
  | some s =>
    cases g : follow b 65535 number with
    | some t => rw [follow_more g] at h; exact h
    | none =>
      obtain ⟨l, l1, l2, l3⟩ := follow_way h g
      have := l2.length_le_of_subset fun x hx => (l3 x hx).1
      rw [l1, List.length_range'] at this
      exact absurd this (by decide)

theorem string_succ (b : Bytes) (number : Nat) : Spec.Hii.string b number =
    match Spec.Hii.named b number with
    | none => none
    | some a =>
      if a.found.kind = 2 then some ⟨a.found.wide, a.found.font, a.start, a.end_⟩
      else if a.found.kind = 3 then Spec.Hii.string b a.found.from_
      else none := by
  unfold Spec.Hii.string
  rw [show 65536 = 65535 + 1 from rfl, follow_succ]
  cases Spec.Hii.named b number with
  | none => rfl
  | some a => dsimp only; rw [follow_enough]

theorem follow_right {b : Bytes} {s : Text} : ∀ {turns number : Nat}, follow b turns number = some s →
    Ends b s.wide s.start s.end_ ∧ s.font < 256 := by
  intro turns
  induction turns with
  | zero => intro number h; cases h
  | succ turns ih =>
    intro number h
    rw [follow_succ] at h
    split at h
    next => cases h
    next a e =>
    split at h
    next k =>
      cases h
      obtain ⟨-, so, te⟩ := named_right e
      obtain ⟨g, sa, e, -⟩ := so.head
      exact ⟨(te k).2.2, by dsimp only; rw [e]; exact sa.font⟩
    next k =>
    split at h
    next => exact ih h
    next => cases h

/-! ## Fonts -/

/-- A walk goes on, and never back. -/
theorem walk_on {b : Bytes} {stop number fonts : Nat} : ∀ {turns place first top : Nat},
    (walk b stop number fonts turns place first top).kind = 2 →
      place ≤ (walk b stop number fonts turns place first top).place ∧
        2 ≤ (walk b stop number fonts turns place first top).found.kind := by
  intro turns
  induction turns with
  | zero => intro place first top h; cases h
  | succ turns ih =>
    intro place first top h
    rw [walk_succ] at h ⊢
    split at h
    next => cases h
    next c0 =>
    rw [ite_eq_right c0]
    split at h
    next => cases h
    next c1 =>
    rw [ite_eq_right c1]
    split at h
    next => cases h
    next c2 =>
    rw [ite_eq_right c2]
    split at h
    next c3 => rw [ite_eq_left c3]; exact ⟨Nat.le_refl _, by dsimp only; omega⟩
    next c3 =>
      rw [ite_eq_right c3]
      have := (block_right (b := b) (stop := stop) (place := place) (by omega)).1.next.1
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨by omega, h2⟩

theorem font_right {b : Bytes} {place number form end_ next : Nat}
    (h : Spec.Hii.font b place = some (number, form, end_, next)) :
    number < 256 ∧ 0 < form ∧ Ends b 2 (form + 6) end_ ∧ end_ ≤ next ∧ place < next ∧ next ≤ b.size := by
  unfold Spec.Hii.font at h
  dsimp only at h
  have low : place ≤ if place = 0 then Spec.Hii.blocks b 0 else place := by split <;> omega
  generalize (if place = 0 then Spec.Hii.blocks b 0 else place) = from_ at h low
  split at h
  case isFalse => cases h
  rename_i k
  have f : let a := Spec.Hii.go b b.size 0 1 from_
      1 ≤ a.first ∧ a.found = Spec.Hii.block b b.size a.place ∧ (1 = 1 ∧ a.found.kind = 5 ∨
        a.first ≤ 0 ∧ 0 < a.first + a.found.count) := walk_found k
  have o : let a := Spec.Hii.go b b.size 0 1 from_
      from_ ≤ a.place ∧ 2 ≤ a.found.kind := walk_on k
  dsimp only at f o
  generalize Spec.Hii.go b b.size 0 1 from_ = w at h f o
  obtain ⟨f1, f2, f3⟩ := f
  have f3 : w.found.kind = 5 := by omega
  have so := (block_right (b := b) (stop := b.size) (place := w.place) (by rw [← f2]; omega)).1
  rw [← f2] at so
  split at h
  next => cases h
  next e he =>
    cases h
    obtain ⟨g, sa, eq, nx⟩ := so.head
    have five : g.kind = 5 := by rw [eq] at f3; exact f3
    have fo := sa.form five
    have wi := sa.within
    have st := sa.starts
    have nx := nx (by omega)
    have fl : w.found.start = w.found.from_ + 6 ∧ w.found.limit = w.found.next ∧ w.found.font < 256 := by
      rw [eq]
      exact ⟨fo.1, by dsimp only; omega, sa.font⟩
    have fr : 0 < w.found.from_ := by rw [eq]; dsimp only; omega
    rw [fl.1, fl.2.1] at he
    have := (texts_some he).2.2 (by decide)
    have sn := so.next
    exact ⟨fl.2.2, fr, ends_right (.inr rfl) sn.2 he, this.2, by omega, sn.2⟩

end LeanBoot.Core.Hii

/-!
# A package in its list and by itself

A list is checked with its packages in it, and each is read by itself later. That is the same: every
place is moved by where the package starts. Bytes after the end of a package differ, and no answer
depends on them.
-/

namespace LeanBoot.Core.Hii

open LeanBoot.Spec.Hii (Block Walk walk texts wrong layouts)

variable {b c : Bytes} {p len : Nat}

/-- `c` has the bytes of `b` from `p` on, `len` of them. -/
def Within (b c : Bytes) (p len : Nat) : Prop := ∀ i < len, c.byte i = b.byte (p + i)

theorem Within.little (h : Within b c p len) : ∀ {k i : Nat}, i + k ≤ len → b.little (p + i) k = c.little i k := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro i lt
    simp only [Bytes.little]
    rw [h i (by omega), Nat.add_assoc, ih (by omega)]

theorem texts_same (h : Within b c p len) {stop wide also : Nat} (hs : stop ≤ len) :
    ∀ {turns count place : Nat}, texts b (p + stop) wide also turns count (p + place) =
      (texts c stop wide also turns count place).map (p + ·) := by
  intro turns
  induction turns with
  | zero => intros; rfl
  | succ turns ih =>
    intro count place
    rw [texts_succ, texts_succ]
    by_cases z : count = 0
    · rw [ite_eq_left z, ite_eq_left z]; rfl
    rw [ite_eq_right z, ite_eq_right z]
    by_cases d : stop < place + wide
    · rw [ite_eq_left (show p + stop < p + place + wide by omega), ite_eq_left d]; rfl
    rw [ite_eq_right (show ¬ p + stop < p + place + wide by omega), ite_eq_right d, h.little (by omega),
      Nat.add_assoc, ih, ih]
    split <;> rfl

theorem after_same (h : Within b c p len) {stop wide also count place : Nat} (hs : stop ≤ len) :
    Spec.Hii.after b (p + stop) wide also count (p + place) =
      (Spec.Hii.after c stop wide also count place).map (p + ·) := by
  unfold Spec.Hii.after
  rw [Nat.add_sub_add_left]
  exact texts_same h hs

/-- A head whose texts would start after the end is of no block. -/
theorem block_short {b : Bytes} {stop place : Nat} (two : 2 ≤ (Spec.Hii.head b stop place).kind)
    (h : stop < (Spec.Hii.head b stop place).start) : Spec.Hii.block b stop place = wrong := by
  have sa := head_sane b two
  rw [block_eq, ite_eq_right (by omega)]
  generalize Spec.Hii.head b stop place = g at sa h
  split
  next => rfl
  next e he =>
    have te := texts_some he
    have wi := sa.within
    have lo := sa.low
    refine ite_eq_left ?_
    by_cases z : g.many = 0
    · have := te.2.1 z
      split <;> omega
    · have := te.2.2 z
      omega

/-- The head `x` of a block says in its list what `y` says in the package. -/
structure Moved (p : Nat) (x y : Block) : Prop where
  /-- The numbers are the same. -/
  same : x.kind = y.kind ∧ x.font = y.font ∧ x.count = y.count ∧ x.many = y.many ∧ x.wide = y.wide
  /-- The places are moved. -/
  places : 2 ≤ y.kind → x.start = p + y.start ∧ (y.kind = 2 ∨ x.next = p + y.next) ∧
    (y.many = 0 ∨ x.limit = p + y.limit)

/-- Two heads say the same, or neither is of a block that can be read. -/
def Alike (p : Nat) (b c : Bytes) (stop place : Nat) : Prop :=
  Moved p (Spec.Hii.head b (p + stop) (p + place)) (Spec.Hii.head c stop place) ∨
    Spec.Hii.block b (p + stop) (p + place) = wrong ∧ Spec.Hii.block c stop place = wrong

theorem alike_short {stop place : Nat} {x y : Block} (hx : Spec.Hii.head b (p + stop) (p + place) = x)
    (hy : Spec.Hii.head c stop place = y) (kx : 2 ≤ x.kind) (ky : 2 ≤ y.kind) (sx : p + stop < x.start)
    (sy : stop < y.start) : Alike p b c stop place :=
  .inr ⟨block_short (by rw [hx]; exact kx) (by rw [hx]; exact sx),
    block_short (by rw [hy]; exact ky) (by rw [hy]; exact sy)⟩

theorem moved_textual {stop wide font count start start' : Nat} (e : start' = p + start) :
    Moved p (Spec.Hii.textual (p + stop) wide font count start') (Spec.Hii.textual stop wide font count start) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨e, .inl rfl, .inr rfl⟩⟩

theorem extended_alike (h : Within b c p len) {stop place head length length' : Nat} (hs : stop ≤ len)
    (h3 : 3 ≤ head) (hl : place + head ≤ stop → length' = length)
    (hx : Spec.Hii.head b (p + stop) (p + place) = Spec.Hii.extended b (p + stop) (p + place) head length')
    (hy : Spec.Hii.head c stop place = Spec.Hii.extended c stop place head length) :
    Alike p b c stop place := by
  by_cases r : place + head ≤ stop
  case neg =>
    have x0 : Spec.Hii.extended b (p + stop) (p + place) head length' = wrong := ite_eq_left (by omega)
    have y0 : Spec.Hii.extended c stop place head length = wrong := ite_eq_left (by omega)
    rw [x0] at hx
    rw [y0] at hy
    refine .inl ?_
    rw [hx, hy]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => absurd g (by decide)⟩
  rw [hl r] at hx
  unfold Spec.Hii.extended at hx hy
  rw [Nat.add_assoc p place 1, h.little (by omega)] at hx
  by_cases d : length < head ∨ stop < place + length
  · rw [ite_eq_left (by omega)] at hx
    rw [ite_eq_left d] at hy
    refine .inl ?_
    rw [hx, hy]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => absurd g (by decide)⟩
  rw [ite_eq_right (by omega)] at hx
  rw [ite_eq_right d] at hy
  by_cases f : c.little (place + 1) 1 = 0x40
  case neg =>
    rw [ite_eq_right f] at hx hy
    refine .inl ?_
    rw [hx, hy]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨Nat.add_assoc .., .inr (Nat.add_assoc ..), .inl rfl⟩⟩
  rw [ite_eq_left f] at hx hy
  by_cases r' : place + head + 7 ≤ stop
  · rw [Nat.add_assoc p place head, h.little (by omega)] at hx
    refine .inl ?_
    rw [hx, hy]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨Nat.add_assoc .., .inr (Nat.add_assoc ..),
      .inr (Nat.add_assoc ..)⟩⟩
  · exact alike_short hx hy (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)

theorem head_alike (h : Within b c p len) {stop place : Nat} (hs : stop ≤ len) : Alike p b c stop place := by
  have hx : Spec.Hii.head b (p + stop) (p + place) = _ := rfl
  have hy : Spec.Hii.head c stop place = _ := rfl
  conv at hx => rhs; unfold Spec.Hii.head
  conv at hy => rhs; unfold Spec.Hii.head
  dsimp only at hx hy
  have none_ : ∀ {k : Nat} {x : Block}, k < 2 → x = { kind := k } →
      Spec.Hii.head b (p + stop) (p + place) = x → Spec.Hii.head c stop place = x → Alike p b c stop place := by
    intro k x lt e ex ey
    subst e
    refine .inl ?_
    rw [ex, ey]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun g => absurd g (by dsimp only; omega)⟩
  by_cases c0 : stop ≤ place
  · rw [ite_eq_left (by omega)] at hx
    rw [ite_eq_left c0] at hy
    exact none_ (by decide) rfl hx hy
  rw [ite_eq_right (by omega), h.little (by omega)] at hx
  rw [ite_eq_right c0] at hy
  generalize c.little place 1 = sort at hx hy
  simp only [Nat.add_assoc] at hx
  have b1 : place + 2 ≤ stop → b.little (p + (place + 1)) 1 = c.little (place + 1) 1 := fun g => h.little (by omega)
  have b2 : place + 3 ≤ stop → b.little (p + (place + 2)) 1 = c.little (place + 2) 1 := fun g => h.little (by omega)
  have h1 : place + 3 ≤ stop → b.little (p + (place + 1)) 2 = c.little (place + 1) 2 := fun g => h.little (by omega)
  have h2 : place + 4 ≤ stop → b.little (p + (place + 2)) 2 = c.little (place + 2) 2 := fun g => h.little (by omega)
  have l2 : place + 6 ≤ stop → b.little (p + (place + 2)) 4 = c.little (place + 2) 4 := fun g => h.little (by omega)
  by_cases c1 : sort = 0
  · rw [ite_eq_left c1] at hx hy
    exact none_ (by decide) rfl hx hy
  rw [ite_eq_right c1] at hx hy
  by_cases c2 : 0x10 ≤ sort ∧ sort < 0x18
  · rw [ite_eq_left c2] at hx hy
    generalize (if sort < 0x14 then 1 else 2) = wide at hx hy
    by_cases d0 : sort % 4 = 0
    · rw [ite_eq_left d0] at hx hy
      refine .inl ?_
      rw [hx, hy]; exact moved_textual rfl
    rw [ite_eq_right d0] at hx hy
    by_cases d1 : sort % 4 = 1
    · rw [ite_eq_left d1] at hx hy
      by_cases r : place + 2 ≤ stop
      · rw [b1 r] at hx
        refine .inl ?_
        rw [hx, hy]; exact moved_textual rfl
      · exact alike_short hx hy (Nat.le_refl 2) (Nat.le_refl 2) (by unfold Spec.Hii.textual; dsimp only; omega)
          (by unfold Spec.Hii.textual; dsimp only; omega)
    rw [ite_eq_right d1] at hx hy
    by_cases d2 : sort % 4 = 2
    · rw [ite_eq_left d2] at hx hy
      by_cases r : place + 3 ≤ stop
      · rw [h1 r] at hx
        refine .inl ?_
        rw [hx, hy]; exact moved_textual rfl
      · exact alike_short hx hy (Nat.le_refl 2) (Nat.le_refl 2) (by unfold Spec.Hii.textual; dsimp only; omega)
          (by unfold Spec.Hii.textual; dsimp only; omega)
    rw [ite_eq_right d2] at hx hy
    by_cases r : place + 4 ≤ stop
    · rw [b1 (by omega), h2 r] at hx
      refine .inl ?_
      rw [hx, hy]; exact moved_textual rfl
    · exact alike_short hx hy (Nat.le_refl 2) (Nat.le_refl 2) (by unfold Spec.Hii.textual; dsimp only; omega)
        (by unfold Spec.Hii.textual; dsimp only; omega)
  rw [ite_eq_right c2] at hx hy
  have gap : ∀ {k more f f' g g' : Nat}, 2 ≤ k → (place + more ≤ stop → g' = g) →
      Spec.Hii.head b (p + stop) (p + place) =
        { kind := k, from_ := f', count := g', next := p + (place + more), start := p + (place + more) } →
      Spec.Hii.head c stop place =
        { kind := k, from_ := f, count := g, next := place + more, start := place + more } →
      Alike p b c stop place := by
    intro k more f f' g g' hk e ex ey
    by_cases r : place + more ≤ stop
    · rw [e r] at ex
      refine .inl ?_
      rw [ex, ey]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, .inr rfl, .inl rfl⟩⟩
    · exact alike_short ex ey hk hk (by dsimp only; omega) (by dsimp only; omega)
  by_cases c3 : sort = 0x20
  · rw [ite_eq_left c3] at hx hy
    exact gap (by decide) (fun _ => rfl) hx hy
  rw [ite_eq_right c3] at hx hy
  by_cases c4 : sort = 0x21
  · rw [ite_eq_left c4] at hx hy
    exact gap (by decide) h1 hx hy
  rw [ite_eq_right c4] at hx hy
  by_cases c5 : sort = 0x22
  · rw [ite_eq_left c5] at hx hy
    exact gap (by decide) b1 hx hy
  rw [ite_eq_right c5] at hx hy
  by_cases c6 : sort = 0x30
  · rw [ite_eq_left c6] at hx hy
    exact extended_alike h hs (by decide) b2 hx hy
  rw [ite_eq_right c6] at hx hy
  by_cases c7 : sort = 0x31
  · rw [ite_eq_left c7] at hx hy
    exact extended_alike h hs (by decide) h2 hx hy
  rw [ite_eq_right c7] at hx hy
  by_cases c8 : sort = 0x32
  · rw [ite_eq_left c8] at hx hy
    exact extended_alike h hs (by decide) l2 hx hy
  rw [ite_eq_right c8] at hx hy
  exact none_ (by decide) rfl hx hy

/-- A block is the same but for where the next one starts. -/
theorem block_same (h : Within b c p len) {stop place : Nat} (hs : stop ≤ len) :
    let x := Spec.Hii.block b (p + stop) (p + place)
    let y := Spec.Hii.block c stop place
    x.kind = y.kind ∧ x.font = y.font ∧ x.count = y.count ∧ (2 ≤ y.kind → x.next = p + y.next) := by
  dsimp only
  rcases head_alike h (place := place) hs with ⟨⟨k, f, n, m, w⟩, pl⟩ | ⟨e1, e2⟩
  case inr => rw [e1, e2]; exact ⟨rfl, rfl, rfl, fun g => absurd g (by decide)⟩
  have sa := @head_sane c stop place
  rw [block_eq, block_eq]
  generalize Spec.Hii.head b (p + stop) (p + place) = x at k f n m w pl
  generalize Spec.Hii.head c stop place = y at k f n m w pl sa
  by_cases lt : y.kind < 2
  · rw [ite_eq_left (by omega), ite_eq_left lt]
    exact ⟨k, f, n, fun g => by omega⟩
  rw [ite_eq_right (by omega), ite_eq_right lt]
  obtain ⟨p1, p2, p3⟩ := pl (by omega)
  have sa := sa (by omega)
  have e : Spec.Hii.after b x.limit x.wide 0 x.many x.start =
      (Spec.Hii.after c y.limit y.wide 0 y.many y.start).map (p + ·) := by
    rw [m, w, p1]
    rcases p3 with z | l
    · rw [z]; rfl
    · rw [l]; exact after_same h (by have := sa.low; omega)
  rw [e]
  cases Spec.Hii.after c y.limit y.wide 0 y.many y.start with
  | none => exact ⟨rfl, rfl, rfl, fun g => absurd (show 2 ≤ 0 from g) (by decide)⟩
  | some e =>
    dsimp only [Option.map_some]
    rw [show (if x.kind = 2 then p + e else x.next) = p + (if y.kind = 2 then e else y.next) by
      rw [k]
      by_cases g : y.kind = 2
      · rw [ite_eq_left g, ite_eq_left g]
      · rw [ite_eq_right g, ite_eq_right g]; exact p2.resolve_left g]
    generalize (if y.kind = 2 then e else y.next) = nx
    by_cases g : stop < nx
    · rw [ite_eq_left (by omega), ite_eq_left g]; exact ⟨rfl, rfl, rfl, fun g => absurd g (by decide)⟩
    · rw [ite_eq_right (by omega), ite_eq_right g]; exact ⟨k, f, n, fun _ => rfl⟩

/-- So a walk to the end goes the same way. -/
theorem walk_same (h : Within b c p len) {stop : Nat} (hs : stop ≤ len) : ∀ {turns place first top : Nat},
    (walk b (p + stop) 0 0 turns (p + place) first top).kind = 1 →
      (walk c stop 0 0 turns place first top).kind = 1 := by
  intro turns
  induction turns with
  | zero => intro place first top g; cases g
  | succ turns ih =>
    intro place first top g
    obtain ⟨k, f, n, nx⟩ := block_same h (place := place) hs
    rw [walk_succ, k, f, n] at g
    rw [walk_succ]
    split at g
    next => cases g
    next c0 =>
    rw [ite_eq_right c0]
    split at g
    next c1 => rw [ite_eq_left c1]
    next c1 =>
    rw [ite_eq_right c1]
    split at g
    next => cases g
    next c2 =>
    rw [ite_eq_right c2]
    split at g
    next => cases g
    next c3 =>
      rw [ite_eq_right c3]
      rw [nx (by omega)] at g
      exact ih g

/-- A package of strings that can be read in its list can be read by itself. -/
theorem strings_same (h : Within b c p len) (hl : 12 ≤ len)
    (g : (Spec.Hii.strings b p (p + len)).isSome = true) : (Spec.Hii.strings c 0 len).isSome = true := by
  unfold Spec.Hii.strings at g ⊢
  have bl : Spec.Hii.blocks b p = p + Spec.Hii.blocks c 0 := by
    unfold Spec.Hii.blocks
    rw [h.little (by omega), Nat.zero_add]
  rw [bl] at g
  generalize Spec.Hii.blocks c 0 = o at g
  by_cases d : len < o
  · rw [ite_eq_left (by omega)] at g; cases g
  rw [ite_eq_right (by omega), after_same h (by omega), after_same h (by omega)] at g
  rw [ite_eq_right d, Nat.zero_add]
  cases e1 : Spec.Hii.after c o 1 0 1 46 with
  | none => rw [e1] at g; cases g
  | some l =>
  cases e2 : Spec.Hii.after c o 1 59 1 46 with
  | none => rw [e1, e2] at g; cases g
  | some f =>
  rw [e1, e2] at g
  dsimp only [Option.map_some] at g ⊢
  unfold Spec.Hii.go at g ⊢
  rw [Nat.add_sub_add_left] at g
  split at g
  next k => rw [ite_eq_left (walk_same h (Nat.le_refl _) k)]; rfl
  next => cases g

/-! ## Keyboard layouts -/

theorem layout_same (h : Within b c p len) {place : Nat} :
    Spec.Hii.layout b (p + len) (p + place) = (Spec.Hii.layout c len place).map (p + ·) := by
  unfold Spec.Hii.layout
  by_cases d : len < place + 2
  · rw [ite_eq_left (.inl (by omega)), ite_eq_left (.inl d)]; rfl
  rw [h.little (by omega)]
  by_cases g : len < place + 2 ∨ c.little place 2 < 23 ∨ len < place + c.little place 2
  · rw [ite_eq_left (by omega), ite_eq_left g]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right g, Nat.add_assoc]; rfl

theorem layouts_same (h : Within b c p len) : ∀ {count place : Nat},
    layouts b (p + len) count (p + place) = layouts c len count place := by
  intro count
  induction count with
  | zero => intros; rfl
  | succ count ih =>
    intro place
    rw [layouts_succ, layouts_succ, layout_same h]
    cases Spec.Hii.layout c len place with
    | none => rfl
    | some next => exact ih

end LeanBoot.Core.Hii

/-!
# Lists of packages: the promises

`packages` is what the firmware makes of the answers of the linked calls.
-/

namespace LeanBoot.Core.Hii

open LeanBoot.Core.DeviceTree (bytes)
open LeanBoot.Hii (Reader Strings Text Ends Tiled Layouts part)
open LeanBoot.Spec.Hii (Question ask answer tiled seek)

/-! ## Asking -/

/-- Nothing is run for more bytes than 64 bits can count, and no list has as many. -/
noncomputable def look (c : Call) (b : Bytes) : Option (List Nat) :=
  if b.size < 2 ^ 64 then caller.running ⟨.ofNat b.size, 32, by decide⟩ (c, b.byte, fun _ => 0) else none

/-- The same for the call that finds a string. -/
noncomputable def pursue (number : UInt64) (b : Bytes) : Option (List Nat) :=
  if b.size < 2 ^ 64 then follower.running ⟨.ofNat b.size, 32, by decide⟩ (number, b.byte, fun _ => 0) else none

/-- No number that does not fit in a word is asked for. -/
noncomputable def within (k : Nat) (f : UInt64 → Option (List Nat)) : Option (List Nat) :=
  if k < 2 ^ 64 then f (.ofNat k) else none

/-- What the firmware makes of lists and packages. -/
noncomputable def packages : Reader where
  good b := (look .good b).isSome
  package b place := match within place fun p => look (.package p) b with
    | some [kind, next] => some (kind, next)
    | _ => none
  typed b kind low high place := match within kind fun k => within low fun l => within high fun h =>
      within place fun p => look (.typed k l h p) b with
    | some [found] => some found
    | _ => none
  strings b := match look .strings b with
    | some [languages, language, numbers, place, font] => some ⟨languages, language, numbers, place, font⟩
    | _ => none
  named b number := match within number fun k => look (.named k) b with
    | some [place, first, kind, font, from_, count, next, wide, start, end_] =>
      some ⟨place, first, kind, font, from_, count, next, wide, start, end_⟩
    | _ => none
  string b number := match within number fun k => pursue k b with
    | some [wide, font, start, end_] => some ⟨wide, font, start, end_⟩
    | _ => none
  font b place := match within place fun p => look (.font p) b with
    | some [number, form, end_, next] => some ⟨number, form, end_, next⟩
    | _ => none
  face b := match look .face b with
    | some [end_] => some end_
    | _ => none
  layout b i place := match within i fun i => within place fun p => look (.layout i p) b with
    | some [next] => some next
    | _ => none

/-- The bytes that a call sees: after the end there is nothing. -/
def cut (b : Bytes) : Bytes := bytes b.size b.byte

theorem size_eq {k : Nat} (h : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem ask_big {q : Question} {b : Bytes} (h : ¬ b.size < 2 ^ 32) : ask q (cut b) = none :=
  ask_none (.inl (show 2 ^ 32 ≤ b.size by omega))

theorem look_eq (c : Call) (b : Bytes) : look c b = ask c.question (cut b) := by
  unfold look
  by_cases h : b.size < 2 ^ 64
  · rw [ite_eq_left h, caller_kept.equal]
    show ask c.question (bytes (UInt64.ofNat b.size).toNat b.byte) = _
    rw [size_eq h]; rfl
  · rw [ite_eq_right h, ask_big (by omega)]

theorem pursue_eq (number : UInt64) (b : Bytes) : pursue number b = ask (.string number.toNat) (cut b) := by
  unfold pursue
  by_cases h : b.size < 2 ^ 64
  · rw [ite_eq_left h, follower_kept.equal]
    show ask (.string number.toNat) (bytes (UInt64.ofNat b.size).toNat b.byte) = _
    rw [size_eq h]; rfl
  · rw [ite_eq_right h, ask_big (by omega)]

/-- An answer to a question is the specification's, and the bytes are not too many. -/
theorem ask_answer {q : Question} {b : Bytes} {l : List Nat} (h : ask q (cut b) = some l) :
    b.size < 2 ^ 32 ∧ q.place ≤ b.size ∧ answer (cut b) q = some l := by
  unfold ask at h
  split at h
  next => cases h
  next c =>
    have : ¬ (2 ^ 32 ≤ b.size ∨ b.size < q.place) := c
    exact ⟨by omega, by omega, h⟩

theorem cut_byte {b : Bytes} {i : Nat} (h : i < b.size) : (cut b).byte i = b.byte i := ite_eq_left h

theorem cut_little {b : Bytes} : ∀ {k i : Nat}, i + k ≤ b.size → (cut b).little i k = b.little i k := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro i h
    simp only [Bytes.little]
    rw [ih (by omega), cut_byte (by omega)]

theorem cut_ends {b : Bytes} {wide start end_ : Nat} (h : Ends (cut b) wide start end_) : Ends b wide start end_ := by
  obtain ⟨hw, le, k, e, z, no⟩ := h
  have le : end_ ≤ b.size := le
  have last : start + wide * k + wide ≤ b.size := by rw [Nat.mul_succ] at e; omega
  refine ⟨hw, le, k, e, by rw [← cut_little last]; exact z, fun i hi => ?_⟩
  rw [← cut_little (by have := Nat.mul_le_mul_left wide (Nat.le_of_lt hi); omega)]
  exact no i hi

theorem cut_part {b : Bytes} {p len : Nat} (h : p + len ≤ b.size) : Within (cut b) (cut (part b ⟨p, len⟩)) p len :=
  fun i hi => by
    rw [cut_byte (b := part b ⟨p, len⟩) hi, cut_byte (by omega)]; rfl

/-! ## What each answer is -/

variable {b : Bytes}

theorem good_is (h : packages.good b = true) : Spec.Hii.good (cut b) = true ∧ b.size < 2 ^ 32 := by
  unfold packages at h
  dsimp only at h
  rw [look_eq] at h
  obtain ⟨l, e⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨h1, -, h3⟩ := ask_answer e
  refine ⟨?_, h1⟩
  unfold answer Call.question at h3
  dsimp only at h3
  split at h3
  next g => exact g
  next => cases h3

theorem package_is {place : Nat} (h : b.size < 2 ^ 32) : packages.package b place =
    (Spec.Hii.package (cut b) place).map fun f => (f.kind, f.next) := by
  have far : b.size < place → Spec.Hii.package (cut b) place = none := fun g =>
    ite_eq_left (.inl (show b.size < place + 4 by omega))
  unfold packages within
  dsimp only
  by_cases c : place < 2 ^ 64
  · rw [ite_eq_left c, look_eq]
    unfold Call.question
    dsimp only
    rw [size_eq c]
    by_cases d : b.size < place
    · rw [ask_none (.inr d), far d]; rfl
    · rw [ask_some (show ¬ (2 ^ 32 ≤ b.size ∨ b.size < place) by omega)]
      unfold answer
      dsimp only
      cases Spec.Hii.package (cut b) place <;> rfl
  · rw [ite_eq_right c, far (by omega)]; rfl

theorem package_some {place kind next : Nat} (h : packages.package b place = some (kind, next)) :
    Spec.Hii.package (cut b) place = some ⟨kind, next⟩ ∧ b.size < 2 ^ 32 := by
  by_cases c : b.size < 2 ^ 32
  · rw [package_is c] at h
    cases e : Spec.Hii.package (cut b) place with
    | none => rw [e] at h; cases h
    | some f => rw [e] at h; cases h; exact ⟨rfl, c⟩
  · unfold packages within at h
    dsimp only at h
    by_cases d : place < 2 ^ 64
    · rw [ite_eq_left d, look_eq, ask_big (by omega)] at h; cases h
    · rw [ite_eq_right d] at h; cases h

theorem strings_is (h : b.size < 2 ^ 32) : packages.strings b =
    (Spec.Hii.strings (cut b) 0 b.size).map fun s => ⟨s.languages, s.language, s.numbers, s.place, s.font⟩ := by
  unfold packages
  dsimp only
  rw [look_eq, ask_some (show ¬ (2 ^ 32 ≤ b.size ∨ b.size < 0) by omega)]
  unfold answer Call.question
  dsimp only
  rw [show (cut b).size = b.size from rfl]
  cases Spec.Hii.strings (cut b) 0 b.size <;> rfl

theorem strings_big (h : ¬ b.size < 2 ^ 32) : packages.strings b = none := by
  unfold packages
  dsimp only
  rw [look_eq, ask_big (by omega)]

theorem named_far {number : Nat} (h : 0x10000 ≤ number) : Spec.Hii.named b number = none := by
  cases e : Spec.Hii.named b number with
  | none => rfl
  | some a => have := (named_right e).among; omega

theorem string_far {number : Nat} (h : 0x10000 ≤ number) : Spec.Hii.string b number = none := by
  rw [string_succ, named_far h]

theorem named_is {number : Nat} (h : b.size < 2 ^ 32) : packages.named b number =
    (Spec.Hii.named (cut b) number).map fun a => ⟨a.place, a.first, a.found.kind, a.found.font, a.found.from_,
      a.found.count, a.found.next, a.found.wide, a.start, a.end_⟩ := by
  unfold packages within
  dsimp only
  by_cases c : number < 2 ^ 64
  · rw [ite_eq_left c, look_eq]
    unfold Call.question
    dsimp only
    rw [size_eq c, ask_some (show ¬ (2 ^ 32 ≤ b.size ∨ b.size < 0) by omega)]
    unfold answer
    dsimp only
    cases Spec.Hii.named (cut b) number <;> rfl
  · rw [ite_eq_right c, named_far (by omega)]; rfl

theorem string_is {number : Nat} (h : b.size < 2 ^ 32) : packages.string b number =
    (Spec.Hii.string (cut b) number).map fun s => ⟨s.wide, s.font, s.start, s.end_⟩ := by
  unfold packages within
  dsimp only
  by_cases c : number < 2 ^ 64
  · rw [ite_eq_left c, pursue_eq, size_eq c, ask_some (show ¬ (2 ^ 32 ≤ b.size ∨ b.size < 0) by omega)]
    unfold answer
    dsimp only
    cases Spec.Hii.string (cut b) number <;> rfl
  · rw [ite_eq_right c, string_far (by omega)]; rfl

theorem named_big {number : Nat} (h : ¬ b.size < 2 ^ 32) : packages.named b number = none := by
  unfold packages within
  dsimp only
  by_cases c : number < 2 ^ 64
  · rw [ite_eq_left c, look_eq, ask_big (by omega)]
  · rw [ite_eq_right c]

theorem string_big {number : Nat} (h : ¬ b.size < 2 ^ 32) : packages.string b number = none := by
  unfold packages within
  dsimp only
  by_cases c : number < 2 ^ 64
  · rw [ite_eq_left c, pursue_eq, ask_big (by omega)]
  · rw [ite_eq_right c]

theorem layout_is {i place : Nat} (h : b.size < 2 ^ 32) (hi : i < 2 ^ 64) (hp : place ≤ b.size) :
    packages.layout b i place = Spec.Hii.nth (cut b) i place := by
  unfold packages within
  dsimp only
  have c : place < 2 ^ 64 := by omega
  rw [ite_eq_left hi, ite_eq_left c, look_eq]
  unfold Call.question
  dsimp only
  rw [size_eq hi, size_eq c, ask_some (show ¬ (2 ^ 32 ≤ b.size ∨ b.size < place) by omega)]
  unfold answer
  dsimp only
  cases Spec.Hii.nth (cut b) i place <;> rfl

theorem layout_some {i place next : Nat} (h : packages.layout b i place = some next) :
    Spec.Hii.layout (cut b) b.size place = some next := by
  unfold packages within at h
  dsimp only at h
  by_cases c : i < 2 ^ 64
  case neg => rw [ite_eq_right c] at h; cases h
  by_cases d : place < 2 ^ 64
  case neg => rw [ite_eq_left c, ite_eq_right d] at h; cases h
  rw [ite_eq_left c, ite_eq_left d, look_eq] at h
  unfold Call.question at h
  dsimp only at h
  rw [size_eq c, size_eq d] at h
  split at h
  next found e =>
    cases h
    obtain ⟨-, -, e⟩ := ask_answer e
    unfold answer Spec.Hii.nth at e
    dsimp only at e
    split at e
    next =>
      cases g : Spec.Hii.layout (cut b) b.size place with
      | none => rw [show (cut b).size = b.size from rfl, g] at e; cases e
      | some k => rw [show (cut b).size = b.size from rfl, g] at e; cases e; rfl
    next => cases e
  next => cases h

theorem typed_some {kind low high place found : Nat} (h : packages.typed b kind low high place = some found) :
    seek (cut b) kind low high (b.size / 4 + 1) place = some found ∧ b.size < 2 ^ 32 := by
  unfold packages within at h
  dsimp only at h
  by_cases c1 : kind < 2 ^ 64
  case neg => rw [ite_eq_right c1] at h; cases h
  by_cases c2 : low < 2 ^ 64
  case neg => rw [ite_eq_left c1, ite_eq_right c2] at h; cases h
  by_cases c3 : high < 2 ^ 64
  case neg => rw [ite_eq_left c1, ite_eq_left c2, ite_eq_right c3] at h; cases h
  by_cases c4 : place < 2 ^ 64
  case neg => rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left c3, ite_eq_right c4] at h; cases h
  rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left c3, ite_eq_left c4, look_eq] at h
  unfold Call.question at h
  dsimp only at h
  rw [size_eq c1, size_eq c2, size_eq c3, size_eq c4] at h
  split at h
  next k e =>
    cases h
    obtain ⟨hs, -, e⟩ := ask_answer e
    unfold answer Spec.Hii.typed at e
    dsimp only at e
    rw [show (cut b).size = b.size from rfl] at e
    cases g : seek (cut b) kind low high (b.size / 4 + 1) place with
    | none => rw [g] at e; cases e
    | some k => rw [g] at e; cases e; exact ⟨rfl, hs⟩
  next => cases h

theorem font_some {place : Nat} {f : LeanBoot.Hii.Font} (h : packages.font b place = some f) :
    Spec.Hii.font (cut b) place = some (f.number, f.form, f.end_, f.next) := by
  unfold packages within at h
  dsimp only at h
  by_cases c : place < 2 ^ 64
  case neg => rw [ite_eq_right c] at h; cases h
  rw [ite_eq_left c, look_eq] at h
  unfold Call.question at h
  dsimp only at h
  rw [size_eq c] at h
  split at h
  next e =>
    cases h
    obtain ⟨-, -, e⟩ := ask_answer e
    unfold answer at e
    dsimp only at e
    cases g : Spec.Hii.font (cut b) place with
    | none => rw [g] at e; cases e
    | some k => obtain ⟨k1, k2, k3, k4⟩ := k; rw [g] at e; cases e; rfl
  next => cases h

theorem face_some {end_ : Nat} (h : packages.face b = some end_) : Spec.Hii.face (cut b) = some end_ := by
  unfold packages at h
  dsimp only at h
  rw [look_eq] at h
  split at h
  next e =>
    cases h
    obtain ⟨-, -, e⟩ := ask_answer e
    unfold answer Call.question at e
    dsimp only at e
    cases g : Spec.Hii.face (cut b) with
    | none => rw [g] at e; cases e
    | some k => rw [g] at e; cases e; rfl
  next => cases h

/-! ## The promises -/

theorem package_right {place kind next : Nat} (h : Spec.Hii.package (cut b) place = some ⟨kind, next⟩) :
    kind = (b.byte (place + 3)).toNat ∧ place + 4 ≤ next ∧ next ≤ b.size ∧ (kind = 1 → place + 20 ≤ next) := by
  unfold Spec.Hii.package at h
  dsimp only at h
  split at h
  next => cases h
  next c =>
    have c : ¬ (b.size < place + 4 ∨ (cut b).little place 3 < 4 ∨ b.size < place + (cut b).little place 3 ∨
      (cut b).little (place + 3) 1 = 1 ∧ (cut b).little place 3 < 20) := c
    cases h
    refine ⟨?_, by omega, by omega, fun g => by omega⟩
    rw [cut_little (by omega)]
    simp only [Bytes.little]; omega

theorem layouts_right {b : Bytes} {total : Nat} (hs : b.size < 2 ^ 32) (ht : (cut b).little 4 2 = total)
    (lt : total < 65536) : ∀ {count i place : Nat}, i + count = total → place ≤ b.size →
      Spec.Hii.layouts (cut b) b.size count place = true → Layouts (packages.layout b) count i place := by
  intro count
  induction count with
  | zero => intros; trivial
  | succ count ih =>
    intro i place e le h
    rw [layouts_succ] at h
    split at h
    next => cases h
    next next g =>
      refine ⟨next, ?_, ih (by omega) ?_ h⟩
      · rw [layout_is hs (by omega) le]
        unfold Spec.Hii.nth
        rw [ht, ite_eq_left (by omega)]; exact g
      · unfold Spec.Hii.layout at g
        split at g
        next => cases g
        next => cases g; omega

theorem tiled_right (hs : b.size < 2 ^ 32) : ∀ {turns place : Nat}, tiled (cut b) turns place = true →
    Tiled packages b place := by
  intro turns
  induction turns with
  | zero => intro place h; cases h
  | succ turns ih =>
    intro place h
    rw [tiled_succ] at h
    split at h
    next => cases h
    next f e =>
    obtain ⟨kind, next⟩ := f
    have here : packages.package b place = some (kind, next) := by rw [package_is hs, e]; rfl
    obtain ⟨-, r1, r2, -⟩ := package_right e
    dsimp only at h
    split at h
    next k =>
      have := of_decide_eq_true h
      subst k
      rw [show next = b.size from this] at here
      exact .last here
    next k =>
    split at h
    next r =>
      have len : place + (next - place) = next := by omega
      have wi : Within (cut b) (cut (part b ⟨place, next - place⟩)) place (next - place) := cut_part (by omega)
      have ps : (part b ⟨place, next - place⟩).size < 2 ^ 32 := show next - place < 2 ^ 32 by omega
      unfold Spec.Hii.readable at r
      split at r
      next => cases r
      next z =>
      refine .more here k z (fun k4 => ?_) (fun k9 => ?_) (ih h)
      · rw [ite_eq_left k4] at r
        rw [strings_is ps, Option.isSome_map]
        refine strings_same wi ?_ (show (Spec.Hii.strings (cut b) place (place + (next - place))).isSome = true by
          rw [len]; exact r)
        -- The languages start at 46, so there are as many bytes.
        apply Classical.byContradiction
        intro short
        have short : ¬ 12 ≤ next - place := short
        obtain ⟨s, e⟩ := Option.isSome_iff_exists.mp r
        unfold Spec.Hii.strings at e
        split at e
        next => cases e
        next c =>
        split at e
        next => cases e
        next l el =>
          have := (texts_some el).2.2 (by decide)
          omega
      · rw [ite_eq_right (by omega), ite_eq_left k9] at r
        unfold Spec.Hii.keyboard at r
        obtain ⟨r3, r4⟩ := of_decide_eq_true r
        have cnt : (cut b).little (place + 4) 2 = b.little (place + 4) 2 := cut_little (by omega)
        have lt := little_lt b 2 (place + 4)
        rw [cnt, ← len, layouts_same wi] at r4
        exact layouts_right ps ((wi.little (by omega)).symm.trans cnt) lt (Nat.zero_add _)
          (show 6 ≤ next - place by omega) r4
    next => cases h

theorem seek_right {kind low high : Nat} : ∀ {turns place found : Nat},
    seek b kind low high turns place = some found → place ≤ found ∧ kind ≠ 0xdf ∧
      (∃ next, Spec.Hii.package b found = some ⟨kind, next⟩) ∧
      (kind = 1 → b.little (found + 4) 8 = low ∧ b.little (found + 12) 8 = high) := by
  intro turns
  induction turns with
  | zero => intro place found h; cases h
  | succ turns ih =>
    intro place found h
    rw [seek_succ] at h
    split at h
    next => cases h
    next f e =>
    split at h
    next => cases h
    next k =>
    split at h
    next g =>
      cases h
      obtain ⟨g1, g2⟩ := g
      subst g1
      exact ⟨Nat.le_refl _, k, ⟨_, e⟩, g2⟩
    next =>
      have far : place ≤ f.next := by
        unfold Spec.Hii.package at e
        dsimp only at e
        split at e
        next => cases e
        next => cases e; exact Nat.le_add_right _ _
      obtain ⟨g1, g2⟩ := ih h
      exact ⟨Nat.le_trans far g1, g2⟩

theorem strings_right {s : Spec.Hii.Strings} (h : Spec.Hii.strings (cut b) 0 b.size = some s) :
    46 ≤ s.language ∧ s.language ≤ s.languages ∧ s.languages < b.size ∧
      b.byte s.languages = 0 ∧ (b.byte s.language = 0 ∨ b.byte s.language = 0x3b) ∧
      (∀ i, 46 ≤ i → i < s.languages → b.byte i ≠ 0) ∧ (∀ i, 46 ≤ i → i < s.language → b.byte i ≠ 0x3b) ∧
      s.place < b.size ∧ b.byte s.place = 0 ∧ 1 ≤ s.numbers ∧ s.numbers ≤ 0x10000 ∧ s.font < 256 := by
  have one : ∀ {i : Nat}, i < b.size → (cut b).little i 1 = (b.byte i).toNat := fun hi => by
    simp only [Bytes.little]; rw [cut_byte hi]; omega
  have is_ : ∀ {i : Nat} {k : UInt8}, i < b.size → ((cut b).little i 1 = k.toNat ↔ b.byte i = k) := fun hi => by
    rw [one hi, UInt8.toNat_inj]
  unfold Spec.Hii.strings at h
  split at h
  next => cases h
  next c =>
  split at h
  next => cases h
  next l el =>
  split at h
  next => cases h
  next f ef =>
  dsimp only at h
  split at h
  next k =>
    cases h
    obtain ⟨l0, i, l1, l2, l3⟩ := texts_one el
    obtain ⟨f0, j, f1, f2, f3⟩ := texts_one ef
    simp only [Nat.zero_add, Nat.one_mul] at l1 l2 l3 f1 f2 f3
    obtain ⟨g1, g2, g3, g4, g5⟩ := walk_end k (by decide) (by decide)
    have z0 : (cut b).little (46 + i) 1 = 0 := l2.elim id id
    have ji : j ≤ i := Nat.not_lt.mp fun g => (f3 i g).1 z0
    dsimp only
    rw [l1, f1, show 46 + (i + 1) - 1 = 46 + i by omega, show 46 + (j + 1) - 1 = 46 + j by omega]
    refine ⟨by omega, by omega, by omega, (is_ (k := 0) (by omega)).mp z0, ?_, fun q q1 q2 => ?_,
      fun q q1 q2 => ?_, g4, (is_ (k := 0) g4).mp g5, g1, g2, g3⟩
    · exact f2.imp (is_ (k := 0) (by omega)).mp (is_ (k := 0x3b) (by omega)).mp
    · have := (l3 (q - 46) (by omega)).1
      rw [show 46 + (q - 46) = q by omega] at this
      exact fun g => this ((is_ (k := 0) (by omega)).mpr g)
    · have := (f3 (q - 46) (by omega)).2
      rw [show 46 + (q - 46) = q by omega] at this
      exact fun g => this ((is_ (k := 0x3b) (by omega)).mpr g)
  next => cases h

theorem numbers_right {s : Spec.Hii.Strings} (h : Spec.Hii.strings (cut b) 0 b.size = some s) (number : Nat) :
    (Spec.Hii.named (cut b) number).isSome = true ↔ 1 ≤ number ∧ number < s.numbers := by
  unfold Spec.Hii.strings at h
  split at h
  next => cases h
  next =>
  split at h
  next => cases h
  next =>
  split at h
  next => cases h
  next =>
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i k
  cases h
  have w := walk_number (number := number) (top' := 0) (Nat.le_refl 1) k
  dsimp only
  refine Iff.trans ⟨fun g => ?_, fun g => ?_⟩ w
  · obtain ⟨a, e⟩ := Option.isSome_iff_exists.mp g
    apply Classical.byContradiction
    intro no
    unfold Spec.Hii.named at e
    dsimp only at e
    rw [ite_eq_right (show ¬ (Spec.Hii.go (cut b) (cut b).size number 0 _).kind = 2 from no)] at e
    cases e
  · obtain ⟨a, e, -⟩ := named_known (b := cut b) g
    rw [e]; rfl

theorem packages_kept : LeanBoot.Hii.Promise packages where
  package_inside b place kind next h := package_right (package_some h).1
  good_right b h := by
    obtain ⟨g, hs⟩ := good_is h
    unfold Spec.Hii.good at g
    obtain ⟨g1, g2⟩ := of_decide_eq_true g
    have g1 : (cut b).little 16 4 = b.size := g1
    have big : 20 ≤ b.size := by
      apply Classical.byContradiction
      intro short
      rw [show (cut b).size / 4 + 1 = (cut b).size / 4 + 1 from rfl, tiled_succ] at g2
      rw [show Spec.Hii.package (cut b) 20 = none from ite_eq_left (.inl (show b.size < 24 by omega))] at g2
      cases g2
    rw [cut_little (by omega)] at g1
    exact ⟨g1, tiled_right hs g2⟩
  typed_right b kind low high place found h := by
    obtain ⟨s, hs⟩ := typed_some h
    obtain ⟨h1, h2, ⟨next, h3⟩, h4⟩ := seek_right s
    obtain ⟨-, -, r1, r2⟩ := package_right h3
    refine ⟨h1, h2, ⟨next, by rw [package_is hs, h3]; rfl⟩, fun k => ?_⟩
    have := r2 k
    rw [← cut_little (b := b) (by omega), ← cut_little (b := b) (by omega)]
    exact h4 k
  strings_right b all h := by
    by_cases hs : b.size < 2 ^ 32
    · rw [strings_is hs] at h
      obtain ⟨s, e, rfl⟩ := Option.map_eq_some_iff.mp h
      exact strings_right e
    · rw [strings_big hs] at h; cases h
  numbers_right b all h number := by
    by_cases hs : b.size < 2 ^ 32
    · rw [strings_is hs] at h
      obtain ⟨s, e, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [named_is hs, Option.isSome_map]
      exact numbers_right e number
    · rw [strings_big hs] at h; cases h
  named_right b number a h := by
    by_cases hs : b.size < 2 ^ 32
    · rw [named_is hs] at h
      obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨am, so, te⟩ := named_right e
      obtain ⟨g, sa, eq, -⟩ := so.head
      refine ⟨am.2.1, am.2.2.1, am.2.2.2, so.next.1, so.next.2, by dsimp only; rw [eq]; exact sa.font, fun k => ?_⟩
      obtain ⟨t1, t2, t3⟩ := te k
      exact ⟨t1, t2, cut_ends t3⟩
    · rw [named_big hs] at h; cases h
  string_right b number text h := by
    by_cases hs : b.size < 2 ^ 32
    · rw [string_is hs] at h
      obtain ⟨s, e, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := follow_right e
      exact ⟨cut_ends h1, h2⟩
    · rw [string_big hs] at h; cases h
  string_same b number a h := by
    by_cases hs : b.size < 2 ^ 32
    · rw [named_is hs] at h
      obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [string_is hs, string_is hs, string_succ, e]
      dsimp only
      by_cases k : a.found.kind = 2
      · rw [ite_eq_left k, ite_eq_left k]; rfl
      rw [ite_eq_right k, ite_eq_right k]
      by_cases k' : a.found.kind = 3
      · rw [ite_eq_left k', ite_eq_left k']
      · rw [ite_eq_right k', ite_eq_right k']; rfl
    · rw [named_big hs] at h; cases h
  string_none b number h := by
    by_cases hs : b.size < 2 ^ 32
    · rw [named_is hs, Option.map_eq_none_iff] at h
      rw [string_is hs, string_succ, h]; rfl
    · exact string_big hs
  font_right b place f h := by
    obtain ⟨h1, h2, h3, h4⟩ := font_right (font_some h)
    exact ⟨h1, h2, cut_ends h3, h4⟩
  face_right b end_ h := cut_ends (ends_right (.inr rfl) (Nat.le_refl _) (face_some h))
  layout_inside b i place next h := by
    have h := layout_some h
    unfold Spec.Hii.layout at h
    split at h
    next => cases h
    next => cases h; omega

end LeanBoot.Core.Hii

-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Hii.Right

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

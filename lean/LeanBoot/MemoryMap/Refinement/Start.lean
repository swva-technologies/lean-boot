-- SPDX-License-Identifier: MIT
import LeanBoot.MemoryMap.Refinement.Changes

/-!
# Memory map: the map a guest starts with
-/

namespace LeanBoot.Spec.MemoryMap

open LeanBoot.MemoryMap

variable {room : Nat} {s s' : State}

/-- A page is in a run of which something is true. -/
def State.In (s : State) (Q : Kind → Owner → Prop) (p : Nat) : Prop :=
  ∃ r ∈ s.runs, Q r.kind r.owner ∧ r.first ≤ p ∧ p < r.stop

theorem in_local (Q : Kind → Owner → Prop) :
    Local fun r p => Q r.kind r.owner ∧ r.first ≤ p ∧ p < r.stop :=
  ⟨fun h => h.2, fun _ h _ _ _ h1 h2 => ⟨h.1, h1, h2⟩⟩

/-- What a change leaves where. -/
theorem Changed.in_ {r new : Run} (c : Changed room s s' r new) (Q : Kind → Owner → Prop)
    (p : Nat) : s'.In Q p ↔
      if new.first ≤ p ∧ p < new.stop then Q new.kind new.owner else s.In Q p := by
  rw [State.In, c.at_ (in_local Q) p]
  split
  next h => simp [h]
  next => rfl

/-- Nothing belongs to a program. -/
def Quiet (s : State) : Prop := ∀ r ∈ s.runs, r.owner = .free ∨ r.owner = .own

theorem quiet_of_in (h : Good room s) (q : ∀ p, ¬ s.In (fun _ o => ¬ (o = .free ∨ o = .own)) p) :
    Quiet s := fun r hr => by
  have := (h.sound r hr).full
  exact Classical.byContradiction fun x => q r.first ⟨r, hr, x, Nat.le_refl _, by
    simp only [Run.stop]; omega⟩

theorem Changed.quiet {r new : Run} (c : Changed room s s' r new) (q : Quiet s)
    (hn : new.owner = .free ∨ new.owner = .own) : Quiet s' :=
  quiet_of_in c.good fun p x => by
    rw [c.in_] at x
    split at x
    · exact x hn
    · obtain ⟨r, hr, x, -⟩ := x; exact x (q r hr)

/-! ## Adding RAM -/

/-- What adding a range did. -/
structure Added (room : Nat) (s s' : State) (range : Span) : Prop where
  /-- The map is good. -/
  good : Good room s'
  /-- Nothing belongs to a program. -/
  quiet : Quiet s'
  /-- The range's pages are free, and others are as before. -/
  in_ : ∀ Q p, s'.In Q p ↔ (inside range).Holds p ∧ Q .free .free ∨ s.In Q p
  /-- Boot services go on. -/
  ended : s'.ended = s.ended

theorem add_did (h : Good room s) (q : Quiet s) (range : Span) :
    (add room s range).2 = .done → Added room s (add room s range).1 range := by
  unfold add
  simp only
  generalize hr : inside range = pages
  split
  next e =>
    refine fun _ => ⟨h, q, fun Q p => ?_, rfl⟩
    simp only [hr, Span.Holds]
    constructor
    · exact .inr
    · rintro (⟨⟨_, _⟩, -⟩ | x)
      · omega
      · exact x
  next ne =>
    generalize hi : slot s.runs pages.start = i
    split
    next => intro x; cases x
    next c =>
      split
      case isFalse => intro x; cases x
      next room_ =>
        intro _
        simp only [not_or, not_and, Nat.not_lt] at c
        obtain ⟨c1, c2, c3⟩ := c
        replace c2 : ∀ r, s.runs[i - 1]? = some r → i ≠ 0 → r.stop ≤ pages.start :=
          fun r e x => by simpa [e] using c2 x
        replace c3 : ∀ r, s.runs[i]? = some r → pages.start + pages.length ≤ r.first :=
          fun r e => Nat.not_lt.mp fun lt => c3 (by rw [e]; exact decide_eq_true lt)
        -- The map falls in two, and the new run goes between.
        obtain ⟨pre, post, e, hp, h1, h2⟩ : ∃ pre post, s.runs = pre ++ post ∧ pre.length = i ∧
            (∀ x ∈ pre, x.stop ≤ pages.start) ∧
            ∀ x ∈ post, pages.start + pages.length ≤ x.first := by
          have ho := h.ordered
          have later : ∀ {l : List Run}, Ordered l → (∀ r, l[0]? = some r → pages.start + pages.length ≤ r.first) →
              ∀ x ∈ l, pages.start + pages.length ≤ x.first := by
            intro l hl h0 x hx
            cases l with
            | nil => cases hx
            | cons a l =>
              have h0 := h0 a rfl
              rcases List.mem_cons.mp hx with rfl | hx
              · exact h0
              · have := (List.pairwise_cons.mp hl).1 x hx
                simp only [Run.stop] at this; omega
          unfold slot at hi
          split at hi
          next e0 =>
            subst hi
            refine ⟨[], s.runs, rfl, rfl, by simp, later ho fun r hr => c3 r hr⟩
          next j a e0 =>
            obtain ⟨pre, post, e, rfl, g, -⟩ := last_some e0
            subst hi
            have ho' := ho
            rw [e] at ho'
            obtain ⟨-, p2, p3⟩ := List.pairwise_append.mp ho'
            have sa := (h.sound a (by rw [e]; simp)).full
            have ha : a.stop ≤ pages.start := c2 a (by rw [e]; simp) (by omega)
            refine ⟨pre ++ [a], post, by simp [e], by simp, fun x hx => ?_,
              later (List.pairwise_cons.mp p2).2 fun r hr => c3 r ?_⟩
            · rcases List.mem_append.mp hx with hx | hx
              · have := p3 x hx a (by simp)
                simp only [Run.stop] at *; omega
              · cases List.mem_singleton.mp hx; exact ha
            · rw [e, List.getElem?_append_right (by omega)]; simpa using hr
        have e1 : s.runs.take i = pre := by rw [e, ← hp]; simp
        have e2 : s.runs.drop i = post := by rw [e, ← hp]; simp
        have hs := h.sound
        have ho := h.ordered
        rw [e1, e2]
        rw [e] at hs ho room_
        have low : pages.start + pages.length ≤ pageLimit := c1
        have sound : ∀ x ∈ pre ++ ⟨pages.start, pages.length, .free, .free, 0⟩ :: post, Sound x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hs x (by simp [hx])
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact free_sound (Nat.pos_of_ne_zero ne) low
            · exact hs x (by simp [hx])
        have good : Good room { s with
            runs := tidy (pre ++ ⟨pages.start, pages.length, .free, .free, 0⟩ :: post)
            key := s.key + 1 } := by
          refine ⟨tidy_all (fun _ _ => join_sound) sound, tidy_ordered ?_, tidy_neat _, ?_, room_.1⟩
          · obtain ⟨p1, p2, p3⟩ := List.pairwise_append.mp ho
            refine List.pairwise_append.mpr ⟨p1, List.pairwise_cons.mpr ⟨h2, p2⟩, fun a ha b hb => ?_⟩
            rcases List.mem_cons.mp hb with rfl | hb
            · exact h1 a ha
            · exact p3 a ha b hb
          · refine Nat.le_trans (tidy_length _) (Nat.le_trans (Nat.le_of_eq ?_) room_.2)
            simp only [List.length_append, List.length_cons]; omega
        have in_ : ∀ Q p, State.In { s with
            runs := tidy (pre ++ ⟨pages.start, pages.length, .free, .free, 0⟩ :: post)
            key := s.key + 1 } Q p ↔ pages.Holds p ∧ Q .free .free ∨ s.In Q p := by
          intro Q p
          unfold State.In
          rw [tidy_any ((in_local Q).join p), e]
          simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left,
            Span.Holds, Run.stop]
          constructor
          · rintro (x | ⟨x, y⟩ | x)
            · exact .inr (.inl x)
            · exact .inl ⟨y, x⟩
            · exact .inr (.inr x)
          · rintro (⟨y, x⟩ | x | x)
            · exact .inr (.inl ⟨x, y⟩)
            · exact .inl x
            · exact .inr (.inr x)
        refine ⟨good, quiet_of_in good fun p x => ?_, by rw [hr]; exact in_, rfl⟩
        rcases (in_ _ p).mp x with ⟨-, x⟩ | ⟨r, hr, x, -⟩
        · exact x (.inl rfl)
        · exact x (q r hr)

end LeanBoot.Spec.MemoryMap

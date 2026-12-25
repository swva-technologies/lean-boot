-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.MemoryMap.Changes

/-!
# Memory map: the map a guest starts with

After every range of RAM was added and every range of the firmware's was taken, the map
covers exactly the RAM, and what is not free is exactly the RAM that was taken.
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

theorem paged_local : Local Run.Paged :=
  ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun h0 h _ _ _ h1 h2 => ⟨h.1, h1, h2, fun x => absurd h0 x⟩⟩

/-- Two runs that hold the same page are one. -/
theorem same_run (h : Ordered s.runs) {a b : Run} (ha : a ∈ s.runs) (hb : b ∈ s.runs) {p : Nat}
    (pa : a.first ≤ p ∧ p < a.stop) (pb : b.first ≤ p ∧ p < b.stop) : a = b := by
  obtain ⟨pre, post, e⟩ := List.append_of_mem ha
  rw [e] at h hb
  simp only [Ordered, List.pairwise_append, List.pairwise_cons, List.mem_cons,
    forall_eq_or_imp] at h
  obtain ⟨-, ⟨h1, -⟩, h2⟩ := h
  rcases List.mem_append.mp hb with hb | hb
  · have := (h2 b hb).1; omega
  · rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · have := h1 b hb; omega

/-- What a change leaves where. -/
theorem Changed.in_ {r new : Run} (c : Changed room s s' r new) (Q : Kind → Owner → Prop)
    (p : Nat) : s'.In Q p ↔
      if new.first ≤ p ∧ p < new.stop then Q new.kind new.owner else s.In Q p := by
  rw [State.In, c.at_ (in_local Q) p]
  split
  next h => simp [h]
  next => rfl

theorem Changed.held {r new : Run} (c : Changed room s s' r new) {p : Nat}
    (h : new.first ≤ p ∧ p < new.stop) : r.first ≤ p ∧ p < r.stop := by
  have := c.within.first; have := c.within.stop; omega

/-- A change covers the same pages. -/
theorem Changed.covers {r new : Run} (c : Changed room s s' r new) (p : Nat) :
    s'.In (fun _ _ => True) p ↔ s.In (fun _ _ => True) p := by
  rw [c.in_]
  split
  next h => simp only [true_iff]; exact ⟨r, c.was, trivial, c.held h⟩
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

/-! ## Taking a range -/

/-- What taking pages did. -/
structure Taken (room : Nat) (s s' : State) (first stop : Nat) : Prop where
  /-- The map is good. -/
  good : Good room s'
  /-- Nothing belongs to a program. -/
  quiet : Quiet s'
  /-- It covers what it did. -/
  covers : ∀ p, s'.In (fun _ _ => True) p ↔ s.In (fun _ _ => True) p
  /-- What was free and in the range is free no more, and nothing else changed. -/
  free : ∀ p, s'.In (fun _ o => o = .free) p ↔
    s.In (fun _ o => o = .free) p ∧ ¬ (first ≤ p ∧ p < stop)
  /-- Boot services go on. -/
  ended : s'.ended = s.ended

theorem takeDown_did {kind : Kind} (ha : askable kind = true) (hk' : kind.isRuntime = false)
    {first : Nat} (most : Nat) : ∀ {s : State} {stop : Nat}, Good room s → Quiet s →
    (takeDown room kind first most stop s).2 = .done →
      Taken room s (takeDown room kind first most stop s).1 first stop := by
  induction most with
  | zero => intro s stop _ _ x; cases x
  | succ most ih =>
    intro s stop h q
    unfold takeDown
    split
    next e =>
      refine fun _ => ⟨h, q, fun _ => Iff.rfl, fun p => ⟨fun x => ⟨x, fun y => ?_⟩, And.left⟩, rfl⟩
      obtain ⟨r, hr, o, p1, p2⟩ := x
      have := last_none e r hr
      simp [o] at this
      omega
    next i r e =>
      obtain ⟨pre, post, el, rfl, g, n⟩ := last_some e
      have hr : r ∈ s.runs := by rw [el]; simp
      simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at g
      obtain ⟨g1, g2, g3, g4⟩ := g
      have sr := h.sound r hr
      have := sr.full
      have low := sr.low
      have hs : r.stop = r.first + r.count := rfl
      have sound : Sound ⟨max r.first first, min r.stop stop - max r.first first, kind, .own, 0⟩ :=
        ⟨by simp only; omega, by simp only [Run.stop] at *; omega, .inr ha, by simp [askable_not_free ha], by simp, by simp,
          by simp, by simp, fun k => by rw [hk'] at k; cases k⟩
      simp only
      rcases change_did (reply := .done) h e sound
        ⟨by simp only; omega, by simp only [Run.stop] at *; omega, .inl (sr.plain (.inl g1))⟩
        (fun k => by rw [sr.free.mp g1] at k; cases k) with x | ⟨s', x, c⟩
      · rw [x]; intro x; cases x
      · rw [x]
        simp only
        intro x
        have t := ih c.good (c.quiet q (.inr rfl)) x
        refine ⟨t.good, t.quiet, fun p => (t.covers p).trans (c.covers p), fun p => ?_,
          t.ended.trans c.ended⟩
        rw [t.free, c.in_]
        have en : (⟨max r.first first, min r.stop stop - max r.first first, kind, .own, 0⟩ : Run).stop
            = min r.stop stop := by simp only [Run.stop] at *; omega
        rw [en]
        simp only
        split
        next y => constructor
                  · rintro ⟨x, -⟩; cases x
                  · rintro ⟨-, x⟩; omega
        next y =>
          constructor
          · rintro ⟨x, z⟩
            refine ⟨x, fun w => ?_⟩
            -- A free page above the run would be in a later one that the search passed over.
            obtain ⟨a, ha, o, p1, p2⟩ := x
            have ho := h.ordered
            rw [el] at ho ha
            obtain ⟨-, -, h3⟩ := List.pairwise_append.mp ho
            rcases List.mem_append.mp ha with ha | ha
            · have := h3 a ha r (by simp); omega
            · rcases List.mem_cons.mp ha with rfl | ha
              · omega
              · have := n a ha
                simp [o] at this
                omega
          · rintro ⟨x, z⟩
            exact ⟨x, by omega⟩

theorem take_did (h : Good room s) (q : Quiet s) (range : Span) (kind : Kind) :
    (take room s range kind).2 = .done → Taken room s (take room s range kind).1
      (around range).start ((around range).start + (around range).length) := by
  unfold take
  split
  case isFalse => intro x; cases x
  next c =>
    split
    next e =>
      intro _
      refine ⟨h, q, fun _ => Iff.rfl, fun p => ⟨fun x => ⟨x, ?_⟩, And.left⟩, rfl⟩
      simp only [around, e, ite_true]; omega
    next => exact takeDown_did c.1 (by simpa using c.2) _ h q

/-! ## The whole start -/

/-- The map after a start that was not refused. -/
structure Begun (room : Nat) (s : State) (rams takes : List Span) : Prop where
  /-- The map is good. -/
  good : Good room s
  /-- Nothing belongs to a program. -/
  quiet : Quiet s
  /-- It covers the RAM. -/
  covers : ∀ p, s.In (fun _ _ => True) p ↔ ∃ r ∈ rams, (inside r).Holds p
  /-- What is free is the RAM that nobody took. -/
  free : ∀ p, s.In (fun _ o => o = .free) p ↔
    (∃ r ∈ rams, (inside r).Holds p) ∧ ¬ ∃ t ∈ takes, (around t).Holds p
  /-- Boot services have not ended. -/
  ended : s.ended = false

theorem fold_refused {α : Type} (f : State × Reply → α → State × Reply)
    (hf : ∀ x a, x.2 ≠ .done → f x a = x) (l : List α) :
    ∀ {x : State × Reply}, (l.foldl f x).2 = .done → x.2 = .done := by
  induction l with
  | nil => exact fun h => h
  | cons a l ih =>
    intro x h
    have := ih h
    exact Classical.byContradiction fun y => by rw [hf x a y] at this; exact y this

theorem setUp_did (rams : List Span) (takes : List (Span × Kind))
    (h : (setUp (add room) (take room) rams takes).2 = .done) :
    Begun room (setUp (add room) (take room) rams takes).1 rams (takes.map (·.1)) := by
  unfold setUp at *
  have h1 := fold_refused _ (fun x a y => ite_eq_right y) _ h
  -- All of the RAM.
  have rams_ : ∀ (l done_ : List Span) (x : State × Reply),
      (l.foldl (fun x range => if x.2 = .done then add room x.1 range else x) x).2 = .done →
      Begun room x.1 done_ [] → Begun room
        (l.foldl (fun x range => if x.2 = .done then add room x.1 range else x) x).1
        (done_ ++ l) [] := by
    intro l
    induction l with
    | nil => intro d x _ b; simpa using b
    | cons a l ih =>
      intro d x hx b
      have x0 : x.2 = .done := fold_refused _ (fun x a y => ite_eq_right y) (a :: l) hx
      simp only [List.foldl_cons, ite_eq_left x0] at hx ⊢
      have x1 := fold_refused _ (fun x a y => ite_eq_right y) l hx
      have t := add_did b.good b.quiet a x1
      have := ih (d ++ [a]) _ hx ⟨t.good, t.quiet, fun p => ?_, fun p => ?_, t.ended.trans b.ended⟩
      · simpa using this
      · rw [t.in_, b.covers]; simp [or_and_right, exists_or, or_comm]
      · rw [t.in_, b.free]; simp [or_and_right, exists_or, or_comm]
  have b0 := rams_ rams [] (fresh, .done) h1
    ⟨⟨by simp [fresh], by simp [fresh, Ordered], trivial, by simp [fresh], by simp [fresh]⟩,
      by simp [Quiet, fresh], by simp [State.In, fresh], by simp [State.In, fresh], rfl⟩
  rw [List.nil_append] at b0
  -- All that the firmware takes.
  have takes_ : ∀ (l : List (Span × Kind)) (done_ : List Span) (x : State × Reply),
      (l.foldl (fun x t => if x.2 = .done then take room x.1 t.1 t.2 else x) x).2 = .done →
      Begun room x.1 rams done_ → Begun room
        (l.foldl (fun x t => if x.2 = .done then take room x.1 t.1 t.2 else x) x).1
        rams (done_ ++ l.map (·.1)) := by
    intro l
    induction l with
    | nil => intro d x _ b; simpa using b
    | cons a l ih =>
      intro d x hx b
      have x0 : x.2 = .done := fold_refused _ (fun x a y => ite_eq_right y) (a :: l) hx
      simp only [List.foldl_cons, ite_eq_left x0] at hx ⊢
      have x1 := fold_refused _ (fun x a y => ite_eq_right y) l hx
      have t := take_did b.good b.quiet a.1 a.2 x1
      have := ih (d ++ [a.1]) _ hx ⟨t.good, t.quiet, fun p => (t.covers p).trans (b.covers p),
        fun p => ?_, t.ended.trans b.ended⟩
      · simpa using this
      · rw [t.free, b.free]
        simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
          not_or, Span.Holds, and_assoc]
  exact takes_ takes [] _ h b0

end LeanBoot.Spec.MemoryMap

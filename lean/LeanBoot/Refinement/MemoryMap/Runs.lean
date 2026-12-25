-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.MemoryMap

/-!
# Memory map: lists of runs

What joining neighbors keeps, what a search finds, and what is where after part of a
run has been replaced. Nothing here is about the running code.
-/

namespace LeanBoot.Spec.MemoryMap

open LeanBoot.MemoryMap

/-- A run that can be in the map. -/
structure Sound (r : Run) : Prop where
  /-- It has a page. -/
  full : 0 < r.count
  /-- It ends inside the address space. -/
  low : r.stop ≤ pageLimit
  /-- Its kind is one that UEFI or a vendor named. -/
  named : r.kind = .free ∨ askable r.kind = true
  /-- Free memory is what nobody owns. -/
  free : r.owner = .free ↔ r.kind = .free
  /-- Only a program asks for memory. -/
  plain : r.owner = .free ∨ r.owner = .own → r.asked = 0
  /-- Pages keep how many were asked for just if they are of a large kind. -/
  small : r.owner = .pages → grain r.kind = 1 → r.asked = 0
  /-- And then there are enough. -/
  large : r.owner = .pages → grain r.kind ≠ 1 → 0 < r.asked ∧ r.asked ≤ r.count
  /-- A block has a size, fits its pages and is not at address 0. -/
  block : r.owner = .block → 0 < r.asked ∧ r.asked ≤ 4096 * r.count ∧ 0 < r.first
  /-- Runtime memory is made of whole 64 KiB frames. -/
  frames : r.kind.isRuntime = true → r.first % 16 = 0 ∧ r.count % 16 = 0

/-- One after the other. -/
def Ordered (rs : List Run) : Prop := rs.Pairwise fun a b => a.stop ≤ b.first

/-- No two neighbors could be one. -/
def Neat : List Run → Prop
  | a :: b :: rest => ¬ joins a b ∧ Neat (b :: rest)
  | _ => True

/-- The two as one. -/
def Run.with (a b : Run) : Run := { a with count := a.count + b.count }

/-! ## Joining -/

theorem any_cons {P : Run → Prop} {a : Run} {l : List Run} :
    (∃ r ∈ a :: l, P r) ↔ P a ∨ ∃ r ∈ l, P r := by simp

theorem tidyFrom_all {P : Run → Prop} (hP : ∀ a b, joins a b → P a → P b → P (a.with b))
    {l : List Run} : ∀ {a : Run}, P a → (∀ r ∈ l, P r) → ∀ r ∈ tidyFrom a l, P r := by
  induction l with
  | nil => intro a ha _ r hr; simp only [tidyFrom, List.mem_singleton] at hr; exact hr ▸ ha
  | cons b l ih =>
    intro a ha hl
    have hb := hl b (by simp)
    have hl' : ∀ r ∈ l, P r := fun r hr => hl r (by simp [hr])
    unfold tidyFrom
    split
    next j => exact ih (hP a b j ha hb) hl'
    next =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ha
      · exact ih hb hl' r hr

theorem tidyFrom_any {P : Run → Prop} (hP : ∀ a b, joins a b → (P (a.with b) ↔ P a ∨ P b))
    {l : List Run} : ∀ {a : Run}, (∃ r ∈ tidyFrom a l, P r) ↔ P a ∨ ∃ r ∈ l, P r := by
  induction l with
  | nil => intro a; simp [tidyFrom]
  | cons b l ih =>
    intro a
    unfold tidyFrom
    split
    next j =>
      have := hP a b j
      rw [Run.with] at this
      rw [ih, this]; simp [or_assoc]
    next => simp only [any_cons, ih]

theorem tidyFrom_head (l : List Run) : ∀ a : Run, ∃ c l', tidyFrom a l = { a with count := c } :: l' := by
  induction l with
  | nil => intro a; exact ⟨a.count, [], rfl⟩
  | cons b l ih =>
    intro a
    unfold tidyFrom
    split
    next => obtain ⟨c, l', e⟩ := ih { a with count := a.count + b.count }; exact ⟨c, l', e⟩
    next => exact ⟨a.count, _, rfl⟩

theorem tidyFrom_neat (l : List Run) : ∀ a : Run, Neat (tidyFrom a l) := by
  induction l with
  | nil => intro a; trivial
  | cons b l ih =>
    intro a
    unfold tidyFrom
    split
    next => exact ih _
    next j =>
      have h := ih b
      obtain ⟨c, l', e⟩ := tidyFrom_head l b
      rw [e] at h ⊢
      exact ⟨j, h⟩

theorem tidyFrom_ordered (l : List Run) : ∀ a : Run, Ordered (a :: l) → Ordered (tidyFrom a l) := by
  induction l with
  | nil => intro a h; exact h
  | cons b l ih =>
    intro a h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    obtain ⟨h3, h4⟩ := List.pairwise_cons.mp h2
    unfold tidyFrom
    split
    next j =>
      refine ih _ (List.pairwise_cons.mpr ⟨fun r hr => ?_, h4⟩)
      have := h3 r hr
      have := j.1
      simp only [Run.stop] at *
      omega
    next =>
      refine List.pairwise_cons.mpr ⟨?_, ih b h2⟩
      exact tidyFrom_all (P := fun r => a.stop ≤ r.first) (fun _ _ _ x _ => x) (h1 b (by simp))
        fun r hr => h1 r (by simp [hr])

theorem tidyFrom_length (l : List Run) : ∀ a : Run, (tidyFrom a l).length ≤ l.length + 1 := by
  induction l with
  | nil => intro a; simp [tidyFrom]
  | cons b l ih =>
    intro a
    unfold tidyFrom
    split
    · have := ih { a with count := a.count + b.count }; simp only [List.length_cons]; omega
    · have := ih b; simp only [List.length_cons]; omega

theorem tidyFrom_blocks (l : List Run) : ∀ a : Run, (∀ r ∈ a :: l, Sound r) →
    (tidyFrom a l).filterMap Run.block? = (a :: l).filterMap Run.block? := by
  have none_ : ∀ x : Run, Sound x → x.asked = 0 → x.block? = none := by
    intro x hx h0
    unfold Run.block?
    split
    next o => have := hx.block o; omega
    next => rfl
  induction l with
  | nil => intro a _; rfl
  | cons b l ih =>
    intro a h
    unfold tidyFrom
    split
    next j =>
      have sa := none_ a (h a (by simp)) j.2.2.2.1
      have sb := none_ b (h b (by simp)) j.2.2.2.2
      have sw := join_sound j (h a (by simp)) (h b (by simp))
      have := ih (a.with b) fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact sw
        · exact h r (by simp [hr])
      rw [Run.with] at this sw
      rw [this]
      simp [sa, sb, none_ _ sw j.2.2.2.1]
    next =>
      rw [List.filterMap_cons, ih b fun r hr => h r (List.mem_cons_of_mem _ hr),
        List.filterMap_cons (l := b :: l)]
where
  /-- Two sound runs that join are a sound one. -/
  join_sound {a b : Run} (j : joins a b) (ha : Sound a) (hb : Sound b) : Sound (a.with b) := by
    obtain ⟨j1, j2, j3, j4, j5⟩ := j
    have := ha.full
    have := hb.low
    simp only [Run.stop] at *
    refine ⟨?_, ?_, ha.named, ha.free, fun _ => j4, fun _ _ => j4, fun o g => ?_, fun o => ?_, fun k => ?_⟩
    · simp only [Run.with]; omega
    · simp only [Run.with, Run.stop]; omega
    · have := (ha.large o g).1; omega
    · have := (ha.block o).1; omega
    · have := ha.frames k
      have := hb.frames (j2 ▸ k)
      simp only [Run.with]; omega

theorem join_sound {a b : Run} (j : joins a b) (ha : Sound a) (hb : Sound b) :
    Sound (a.with b) := tidyFrom_blocks.join_sound j ha hb

theorem tidy_all {P : Run → Prop} (hP : ∀ a b, joins a b → P a → P b → P (a.with b))
    {l : List Run} (h : ∀ r ∈ l, P r) : ∀ r ∈ tidy l, P r := by
  cases l with
  | nil => simp [tidy]
  | cons a l => exact tidyFrom_all hP (h a (by simp)) fun r hr => h r (by simp [hr])

theorem tidy_any {P : Run → Prop} (hP : ∀ a b, joins a b → (P (a.with b) ↔ P a ∨ P b))
    {l : List Run} : (∃ r ∈ tidy l, P r) ↔ ∃ r ∈ l, P r := by
  cases l with
  | nil => simp [tidy]
  | cons a l => simp only [tidy, tidyFrom_any hP, any_cons]

theorem tidy_neat (l : List Run) : Neat (tidy l) := by
  cases l with
  | nil => trivial
  | cons a l => exact tidyFrom_neat l a

theorem tidy_ordered {l : List Run} (h : Ordered l) : Ordered (tidy l) := by
  cases l with
  | nil => exact h
  | cons a l => exact tidyFrom_ordered l a h

theorem tidy_length (l : List Run) : (tidy l).length ≤ l.length := by
  cases l with
  | nil => simp [tidy]
  | cons a l => exact tidyFrom_length l a

theorem tidy_blocks {l : List Run} (h : ∀ r ∈ l, Sound r) :
    (tidy l).filterMap Run.block? = l.filterMap Run.block? := by
  cases l with
  | nil => rfl
  | cons a l => exact tidyFrom_blocks l a h

/-- Joining can start late: what is neat already stays as it is. -/
theorem tidy_append {pre : List Run} : ∀ {a : Run} {l : List Run}, Neat (pre ++ [a]) →
    tidy (pre ++ a :: l) = pre ++ tidyFrom a l := by
  induction pre with
  | nil => intro a l _; rfl
  | cons b pre ih =>
    intro a l h
    cases pre with
    | nil =>
      have : ¬ joins b a := h.1
      simp [tidy, tidyFrom, this]
    | cons c pre =>
      have h' : ¬ joins b c ∧ Neat (c :: pre ++ [a]) := h
      have := ih (a := a) (l := l) h'.2
      simp only [tidy, List.cons_append] at this ⊢
      rw [tidyFrom, ite_eq_right h'.1, this]

/-! ## Searching -/

theorem last_some {good : Run → Bool} {rs : List Run} {i : Nat} {r : Run} :
    last good rs = some (i, r) → ∃ pre post, rs = pre ++ r :: post ∧ pre.length = i ∧
      good r = true ∧ ∀ x ∈ post, good x = false := by
  induction rs generalizing i r with
  | nil => intro h; cases h
  | cons a rs ih =>
    intro h
    unfold last at h
    split at h
    next j x e =>
      cases h
      obtain ⟨pre, post, rfl, rfl, g, n⟩ := ih e
      exact ⟨a :: pre, post, rfl, rfl, g, n⟩
    next e =>
      split at h
      next g => cases h; exact ⟨[], rs, rfl, rfl, g, last_none e⟩
      next => cases h
where
  /-- A search that finds nothing. -/
  last_none {rs : List Run} (h : last good rs = none) : ∀ x ∈ rs, good x = false := by
    induction rs with
    | nil => simp
    | cons a rs ih =>
      unfold last at h
      split at h
      next => cases h
      next e =>
        split at h
        next => cases h
        next g =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simpa using g
          · exact ih e x hx

theorem last_none {good : Run → Bool} {rs : List Run} (h : last good rs = none) :
    ∀ x ∈ rs, good x = false := last_some.last_none h

/-- What is found is the last. -/
theorem last_eq {good : Run → Bool} {pre post : List Run} {r : Run} (g : good r = true)
    (n : ∀ x ∈ post, good x = false) : last good (pre ++ r :: post) = some (pre.length, r) := by
  have h0 : last good post = none := by
    cases e : last good post with
    | none => rfl
    | some x =>
      obtain ⟨_, _, rfl, _, g', _⟩ := last_some e
      rw [n _ (by simp)] at g'; cases g'
  induction pre with
  | nil => simp [last, h0, g]
  | cons a pre ih => simp [last, ih]

/-! ## Replacing part of a run -/

/-- `new` can take the place of part of `r`: it lies in it, and is all of it if `r` may
not be divided. -/
structure Within (r new : Run) : Prop where
  /-- It starts no earlier. -/
  first : r.first ≤ new.first
  /-- It ends no later. -/
  stop : new.stop ≤ r.stop
  /-- Only a run without a size of its own is divided. -/
  whole : r.asked = 0 ∨ new.first = r.first ∧ new.stop = r.stop

/-- The list after a replacement, before joining. -/
def replaced (pre post : List Run) (r new : Run) : List Run :=
  pre ++ (before r new ++ new :: after r new) ++ post

variable {pre post : List Run} {r new : Run}

theorem replaced_sound (h : ∀ x ∈ pre ++ r :: post, Sound x) (hn : Sound new)
    (hw : Within r new) (hr : r.kind.isRuntime = true → new.first = r.first ∧ new.stop = r.stop) :
    ∀ x ∈ replaced pre post r new, Sound x := by
  have sr := h r (by simp)
  have nf := hn.full
  obtain ⟨w1, w2, w3⟩ := hw
  have sl := sr.low
  intro x hx
  simp only [replaced, before, after, List.mem_append, List.mem_cons] at hx
  rcases hx with (hx | hx | rfl | hx) | hx
  · exact h x (by simp [hx])
  · split at hx
    next => cases hx
    next ne =>
      cases List.mem_singleton.mp hx
      have a0 := w3.resolve_right fun x => ne x.1
      simp only [Run.stop] at *
      refine ⟨?_, ?_, sr.named, sr.free, fun _ => a0, fun _ _ => a0, fun o g => ?_, fun o => ?_, fun k => ?_⟩
      · simp only; omega
      · simp only [Run.stop]; omega
      · have := (sr.large o g).1; omega
      · have := (sr.block o).1; omega
      · exact absurd (hr k).1 ne
  · exact hn
  · split at hx
    next => cases hx
    next ne =>
      cases List.mem_singleton.mp hx
      have a0 := w3.resolve_right fun x => ne x.2
      simp only [Run.stop] at *
      refine ⟨?_, ?_, sr.named, sr.free, fun _ => a0, fun _ _ => a0, fun o g => ?_, fun o => ?_, fun k => ?_⟩
      · simp only; omega
      · simp only [Run.stop]; omega
      · have := (sr.large o g).1; omega
      · have := (sr.block o).1; omega
      · exact absurd (hr k).2 ne
  · exact h x (by simp [hx])

theorem replaced_ordered (h : Ordered (pre ++ r :: post)) (hw : Within r new)
    (hn : 0 < new.count) : Ordered (replaced pre post r new) := by
  obtain ⟨w1, w2, -⟩ := hw
  have mid : Ordered (before r new ++ new :: after r new) ∧
      ∀ x ∈ before r new ++ new :: after r new, r.first ≤ x.first ∧ x.stop ≤ r.stop := by
    simp only [Ordered, before, after] at *
    split <;> split <;> simp only [Run.stop] at * <;> simp <;> omega
  unfold Ordered at *
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h
  obtain ⟨p1, ⟨p2, p3⟩, p4⟩ := h
  rw [replaced, List.append_assoc, List.pairwise_append, List.pairwise_append]
  refine ⟨p1, ⟨mid.1, p3, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
  · have := (mid.2 a ha).2; have := p2 b hb; omega
  · rcases List.mem_append.mp hb with hb | hb
    · have := (p4 a ha).1; have := (mid.2 b hb).1; omega
    · exact (p4 a ha).2 b hb

/-- What holds of some run after a replacement. -/
theorem replaced_any {P : Run → Prop} : (∃ x ∈ replaced pre post r new, P x) ↔
    (∃ x ∈ pre, P x) ∨ (∃ x ∈ before r new, P x) ∨ P new ∨ (∃ x ∈ after r new, P x) ∨
      ∃ x ∈ post, P x := by
  simp only [replaced, List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left,
    or_assoc]

/-- Something said of a run and a page in it, which holds of a run made of two just where it
holds of one of them. -/
structure Local (R : Run → Nat → Prop) : Prop where
  /-- It holds only of pages of the run. -/
  inside : ∀ {r p}, R r p → r.first ≤ p ∧ p < r.stop
  /-- Of a run that may be divided, it holds of all its pages or none, whatever its length. -/
  even : ∀ {r p}, r.asked = 0 → R r p → ∀ a c q, a ≤ q → q < a + c →
    R { r with first := a, count := c } q

/-- Where it holds, it holds of the part that has the page. -/
theorem Local.join {R : Run → Nat → Prop} (h : Local R) (p : Nat) (a b : Run)
    (j : joins a b) : R (a.with b) p ↔ R a p ∨ R b p := by
  obtain ⟨j1, j2, j3, j4, j5⟩ := j
  obtain ⟨af, ac, ak, ao, aa⟩ := a
  obtain ⟨bf, bc, bk, bo, ba⟩ := b
  simp only [Run.stop, Run.with] at *
  subst j1 j2 j3 j4 j5
  constructor
  · intro x
    have i := h.inside x
    simp only [Run.stop] at i
    by_cases c : p < af + ac
    · exact .inl (h.even rfl x af ac p i.1 c)
    · exact .inr (h.even rfl x (af + ac) bc p (by omega) (by omega))
  · rintro (x | x) <;> have i := h.inside x <;> simp only [Run.stop] at i
    · exact h.even rfl x af (ac + bc) p i.1 (by omega)
    · exact h.even rfl x af (ac + bc) p (by omega) (by omega)

/-- After a replacement, the pages of `new` are as `new` says, and all others as before. -/
theorem replaced_at {R : Run → Nat → Prop} (hR : Local R) (h : Ordered (pre ++ r :: post))
    (hw : Within r new) (p : Nat) :
    (∃ x ∈ tidy (replaced pre post r new), R x p) ↔
      if new.first ≤ p ∧ p < new.stop then R new p else ∃ x ∈ pre ++ r :: post, R x p := by
  rw [tidy_any (P := fun x => R x p) (hR.join p), replaced_any]
  obtain ⟨w1, w2, w3⟩ := hw
  unfold Ordered at h
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h
  obtain ⟨-, ⟨p2, -⟩, p4⟩ := h
  have in_pre : ∀ x ∈ pre, R x p → p < r.first := fun x hx rx => by
    have := (p4 x hx).1; have := hR.inside rx; omega
  have in_post : ∀ x ∈ post, R x p → r.stop ≤ p := fun x hx rx => by
    have := p2 x hx; have := hR.inside rx; omega
  have in_before : (∃ x ∈ before r new, R x p) ↔ p < new.first ∧ R r p := by
    unfold before
    split
    next e =>
      simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
      intro c x; have := hR.inside x; omega
    next ne =>
      have a0 := w3.resolve_right fun x => ne x.1
      simp only [List.mem_singleton, exists_eq_left]
      constructor
      · intro x
        have i := hR.inside x
        simp only [Run.stop] at i w2
        refine ⟨by omega, ?_⟩
        exact hR.even (r := { r with count := new.first - r.first }) a0 x r.first r.count p i.1
          (by omega)
      · rintro ⟨c, x⟩
        have i := hR.inside x
        exact hR.even a0 x r.first _ p i.1 (by omega)
  have in_after : (∃ x ∈ after r new, R x p) ↔ new.stop ≤ p ∧ R r p := by
    unfold after
    split
    next e =>
      simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
      intro c x; have := hR.inside x; omega
    next ne =>
      have a0 := w3.resolve_right fun x => ne x.2
      simp only [List.mem_singleton, exists_eq_left]
      constructor
      · intro x
        have i := hR.inside x
        simp only [Run.stop] at i w1 w2 ⊢
        refine ⟨by omega, ?_⟩
        exact hR.even (r := { r with first := new.first + new.count, count := _ }) a0 x
          r.first r.count p (by omega) (by omega)
      · rintro ⟨c, x⟩
        have i := hR.inside x
        exact hR.even a0 x new.stop _ p c (by omega)
  rw [in_before, in_after]
  simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left]
  split
  next c =>
    constructor
    · rintro (⟨x, hx, rx⟩ | ⟨a, -⟩ | x | ⟨a, -⟩ | ⟨x, hx, rx⟩)
      · have := in_pre x hx rx; omega
      · omega
      · exact x
      · omega
      · have := in_post x hx rx; omega
    · exact fun x => .inr (.inr (.inl x))
  next c =>
    constructor
    · rintro (x | ⟨-, x⟩ | x | ⟨-, x⟩ | x)
      · exact .inl x
      · exact .inr (.inl x)
      · exact absurd (hR.inside x) c
      · exact .inr (.inl x)
      · exact .inr (.inr x)
    · rintro (x | x | x)
      · exact .inl x
      · by_cases d : p < new.first
        · exact .inr (.inl ⟨d, x⟩)
        · exact .inr (.inr (.inr (.inl ⟨by omega, x⟩)))
      · exact .inr (.inr (.inr (.inr x)))

theorem replaced_blocks (h : ∀ x ∈ pre ++ r :: post, Sound x) (hw : Within r new) :
    (replaced pre post r new).filterMap Run.block? =
      pre.filterMap Run.block? ++ (new.block?.toList ++ post.filterMap Run.block?) := by
  have none_ : ∀ a c, r.asked = 0 → ({ r with first := a, count := c } : Run).block? = none := by
    intro a c h0
    unfold Run.block?
    split
    next o => have := (h r (by simp)).block o; omega
    next => rfl
  have hb : (before r new).filterMap Run.block? = [] := by
    unfold before
    split
    · rfl
    · next ne => simp [none_ r.first _ (hw.whole.resolve_right fun x => ne x.1)]
  have ha : (after r new).filterMap Run.block? = [] := by
    unfold after
    split
    · rfl
    · next ne => simp [none_ _ _ (hw.whole.resolve_right fun x => ne x.2)]
  simp only [replaced, List.filterMap_append, List.filterMap_cons, hb, ha, List.nil_append,
    List.append_assoc]
  cases new.block? <;> simp

end LeanBoot.Spec.MemoryMap

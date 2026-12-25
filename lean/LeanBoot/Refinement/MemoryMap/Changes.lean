-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.MemoryMap.Runs

/-!
# Memory map: what each call of the specification does

`Good` is what is true of the map after any calls. `Changed` says what one successful
change did, page by page, and `step_did` that every call either changed nothing or is one
such change. The promises follow from these two alone.
-/

namespace LeanBoot.Spec.MemoryMap

open LeanBoot.MemoryMap

/-- What is always true of the map. -/
structure Good (room : Nat) (s : State) : Prop where
  /-- Every run makes sense. -/
  sound : ∀ r ∈ s.runs, Sound r
  /-- They are in order and do not overlap. -/
  ordered : Ordered s.runs
  /-- Those that could be one are one. -/
  neat : Neat s.runs
  /-- They fit. -/
  fits : s.runs.length ≤ room
  /-- The key is a 64-bit number. -/
  key : s.key < 2 ^ 64

/-- Part of run `r` became `new`, and nothing else changed. -/
structure Changed (room : Nat) (s s' : State) (r new : Run) : Prop where
  /-- The run was there. -/
  was : r ∈ s.runs
  /-- What replaced part of it. -/
  within : Within r new
  /-- It has a page. -/
  full : 0 < new.count
  /-- The map is good again. -/
  good : Good room s'
  /-- What is where. -/
  at_ : ∀ {R : Run → Nat → Prop}, Local R → ∀ p, (∃ x ∈ s'.runs, R x p) ↔
    if new.first ≤ p ∧ p < new.stop then R new p else ∃ x ∈ s.runs, R x p
  /-- The blocks of the pool. -/
  blocks : ∃ pre post, s.blocks = pre ++ (r.block?.toList ++ post) ∧
    s'.blocks = pre ++ (new.block?.toList ++ post)
  /-- The key went up. -/
  key : s'.key = s.key + 1
  /-- Boot services go on. -/
  ended : s'.ended = s.ended

variable {room : Nat} {s s' : State} {i : Nat} {r new : Run} {reply : Reply}

/-- What a search in the map finds. -/
theorem found_in {good : Run → Bool} (h : last good s.runs = some (i, r)) :
    r ∈ s.runs ∧ good r = true := by
  obtain ⟨pre, post, e, -, g, -⟩ := last_some h
  exact ⟨by rw [e]; simp, g⟩

/-- A change is refused and does nothing, or is what `Changed` says. -/
theorem change_did (h : Good room s) {good : Run → Bool} (hl : last good s.runs = some (i, r))
    (hn : Sound new) (hw : Within r new)
    (hr : r.kind.isRuntime = true → new.first = r.first ∧ new.stop = r.stop) :
    s.change room i r new reply = (s, .refused .outOfResources) ∨
      ∃ s', s.change room i r new reply = (s', reply) ∧ Changed room s s' r new := by
  obtain ⟨pre, post, e, rfl, -, -⟩ := last_some hl
  unfold State.change
  split
  case isFalse => exact .inl rfl
  next c =>
    have hs := h.sound
    have ho := h.ordered
    have e1 : s.runs.take pre.length = pre := by rw [e]; simp
    have e2 : s.runs.drop (pre.length + 1) = post := by
      rw [e, ← List.drop_drop]; simp
    rw [e1, e2, ← replaced]
    rw [e] at hs ho c
    have sound := replaced_sound hs hn hw hr
    refine .inr ⟨_, rfl, ⟨by rw [e]; simp, hw, hn.full, ⟨?_, ?_, ?_, ?_, c.1⟩, fun hR p => ?_, ?_, rfl, rfl⟩⟩
    · exact tidy_all (fun _ _ => join_sound) sound
    · exact tidy_ordered (replaced_ordered ho hw hn.full)
    · exact tidy_neat _
    · refine Nat.le_trans (tidy_length _) (Nat.le_trans (Nat.le_of_eq ?_) c.2)
      simp only [replaced, List.length_append, List.length_cons]; omega
    · rw [e]; exact replaced_at hR ho hw p
    · refine ⟨pre.filterMap Run.block?, post.filterMap Run.block?, ?_, ?_⟩
      · rw [State.blocks, e, List.filterMap_append, List.filterMap_cons]
        cases r.block? <;> rfl
      · exact (tidy_blocks sound).trans (replaced_blocks hs hw)

/-- When there is room for two more runs and one more key, a change is not refused. -/
theorem change_room (h1 : s.key + 1 < 2 ^ 64) (h2 : s.runs.length + 2 ≤ room) :
    ∃ s', s.change room i r new reply = (s', reply) := by
  unfold State.change
  refine ⟨_, ite_eq_left ⟨h1, ?_⟩⟩
  have : (before r new).length ≤ 1 := by unfold before; split <;> simp
  have : (after r new).length ≤ 1 := by unfold after; split <;> simp
  omega

/-! ## Places -/

/-- `n` pages from page `first` are where the program wanted them. -/
def Wanted (first n : Nat) : Place → Prop
  | .any => True
  | .below limit => 4096 * (first + n) ≤ limit + 1
  | .exactly address => 4096 * first = address

theorem under_spot {n g : Nat} {top : Nat} (h : spot.under r n g top ≠ 0) :
    r.first ≤ spot.under r n g top ∧ spot.under r n g top + n ≤ top ∧
      spot.under r n g top % g = 0 := by
  unfold spot.under at *
  simp only at *
  split at h
  next c =>
    rw [ite_eq_left c]
    refine ⟨c.2, ?_, Nat.mul_mod_left _ _⟩
    have := Nat.div_mul_le_self (top - n) g
    omega
  next => exact absurd rfl h

/-- Where a place says that pages go, they are free and where they were wanted. -/
theorem spot_right {place : Place} {n g : Nat} (h : spot place r n g ≠ 0) :
    r.first ≤ spot place r n g ∧ spot place r n g + n ≤ r.stop ∧ spot place r n g % g = 0 ∧
      Wanted (spot place r n g) n place := by
  cases place with
  | any => have := under_spot h; exact ⟨this.1, this.2.1, this.2.2, trivial⟩
  | below limit =>
    have := under_spot h
    simp only [spot, Wanted] at *
    exact ⟨this.1, by omega, this.2.2, by omega⟩
  | exactly address =>
    simp only [spot, Wanted] at *
    by_cases c : address % 4096 = 0 ∧ address / 4096 % g = 0 ∧ r.first ≤ address / 4096 ∧
        address / 4096 + n ≤ r.stop
    · rw [ite_eq_left c]; exact ⟨c.2.2.1, c.2.2.2, c.2.1, by omega⟩
    · exact absurd (ite_eq_right c) h

theorem grain_cases (k : Kind) : grain k = 1 ∨ grain k = 16 := by unfold grain; split <;> simp

theorem grain_pos (k : Kind) : 0 < grain k := by rcases grain_cases k with h | h <;> omega

theorem runtime_grain {k : Kind} (h : k.isRuntime = true) : grain k = 16 := by
  cases k <;> first | rfl | cases h

theorem up_right {n g : Nat} (h : g = 1 ∨ g = 16) : n ≤ up n g ∧ up n g % g = 0 := by
  unfold up; rcases h with rfl | rfl <;> omega

/-! ## Giving out -/

/-- Memory was given out: free pages became `new`. -/
structure Given (room : Nat) (s s' : State) (new : Run) : Prop where
  /-- What changed. -/
  changed : ∃ r, r.owner = .free ∧ Changed room s s' r new
  /-- Page 0 is not among them. -/
  later : new.first ≠ 0

/-- Giving out is refused and does nothing, or gives out free pages at a place that was
wanted. -/
theorem give_did (h : Good room s) {kind : Kind} {owner : Owner} {place : Place}
    {n asked : Nat} {failure : Refusal}
    (sound : ∀ first, first ≠ 0 → first % grain kind = 0 → first + n ≤ pageLimit →
      Sound ⟨first, n, kind, owner, asked⟩) :
    (∃ why, (why = failure ∨ why = .outOfResources) ∧
      s.give room kind owner place n asked failure = (s, .refused why)) ∨
    ∃ s' first, s.give room kind owner place n asked failure = (s', .block (4096 * first)) ∧
      Given room s s' ⟨first, n, kind, owner, asked⟩ ∧
      Wanted first n place := by
  unfold State.give
  simp only
  split
  next => exact .inl ⟨_, .inl rfl, rfl⟩
  next i r e =>
    obtain ⟨hr, g⟩ := found_in e
    simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at g
    have sr := h.sound r hr
    obtain ⟨p1, p2, p3, p4⟩ := spot_right g.2
    have a0 := sr.plain (.inl g.1)
    have := sr.low
    rcases change_did (reply := .block (4096 * spot place r n (grain kind))) h e
      (sound _ g.2 p3 (by omega)) ⟨p1, p2, .inl a0⟩
      (fun k => by rw [sr.free.mp g.1] at k; cases k) with x | ⟨s', x, y⟩
    · exact .inl ⟨_, .inr rfl, x⟩
    · exact .inr ⟨s', _, x, ⟨⟨r, g.1, y⟩, g.2⟩, p4⟩

theorem askable_not_free {kind : Kind} (h : askable kind = true) : kind ≠ .free := by
  rintro rfl; cases h

/-- Pages for a program are a run that can be in the map. -/
theorem pages_sound {kind : Kind} {count : Nat} (ha : askable kind = true) (hc : count ≠ 0) (first : Nat)
    (_ : first ≠ 0) (h1 : first % grain kind = 0) (h2 : first + up count (grain kind) ≤ pageLimit) :
    Sound ⟨first, up count (grain kind), kind, .pages, if grain kind = 1 then 0 else count⟩ := by
  have hk := askable_not_free ha
  have u := up_right (n := count) (grain_cases kind)
  refine ⟨by simp only; omega, h2, .inr ha, by simp [hk], by simp, fun _ g => ite_eq_left g, fun _ g => ?_,
    by simp, fun k => ?_⟩
  · simp only at g ⊢; rw [ite_eq_right g]; omega
  · rw [runtime_grain k] at h1; exact ⟨h1, by have := u.2; rw [runtime_grain k] at this ⊢; exact this⟩

/-- So is a block. -/
theorem block_sound {kind : Kind} {size : Nat} (ha : askable kind = true) (hc : 0 < size) (first : Nat)
    (h0 : first ≠ 0) (h1 : first % grain kind = 0)
    (h2 : first + up ((size - 1) / 4096 + 1) (grain kind) ≤ pageLimit) :
    Sound ⟨first, up ((size - 1) / 4096 + 1) (grain kind), kind, .block, size⟩ := by
  have u := up_right (n := (size - 1) / 4096 + 1) (grain_cases kind)
  have hk := askable_not_free ha
  refine ⟨by simp only; omega, h2, .inr ha, by simp [hk], by simp, by simp, by simp,
    fun _ => ⟨hc, by simp only; omega, Nat.pos_of_ne_zero h0⟩, fun k => ?_⟩
  rw [runtime_grain k] at h1; exact ⟨h1, by have := u.2; rw [runtime_grain k] at this ⊢; exact this⟩

/-! ## Taking back -/

/-- Freed pages are a run that can be in the map. -/
theorem free_sound {first count : Nat} (h1 : 0 < count) (h2 : first + count ≤ pageLimit) :
    Sound ⟨first, count, .free, .free, 0⟩ :=
  ⟨h1, h2, .inl rfl, by simp, by simp, by simp, by simp, by simp, fun k => by cases k⟩

/-- All that a call can do. -/
inductive Did (room : Nat) (s : State) (call : Call) : State → Reply → Prop where
  /-- It was refused. -/
  | refused (why : Refusal) (h : why = .ended ↔ s.ended = true) : Did room s call s (.refused why)
  /-- It gave out pages. -/
  | pages (kind : Kind) (place : Place) (count first : Nat) (s' : State)
      (e : call = .allocatePages kind place count) (live : s.ended = false) (some_ : 0 < count)
      (taken : Given room s s'
        ⟨first, up count (grain kind), kind, .pages, if grain kind = 1 then 0 else count⟩)
      (placed : Wanted first (up count (grain kind)) place) : Did room s call s' (.block (4096 * first))
  /-- It gave out a block. -/
  | block (kind : Kind) (bytes first : Nat) (s' : State) (e : call = .allocatePool kind bytes)
      (live : s.ended = false)
      (taken : Given room s s' ⟨first, up ((max bytes 1 - 1) / 4096 + 1) (grain kind), kind, .block,
        max bytes 1⟩) : Did room s call s' (.block (4096 * first))
  /-- It freed pages: those it was asked to, and the rest of their last 64 KiB frame if they
  are of a large kind. -/
  | freePages (first count pages : Nat) (r : Run) (s' : State)
      (e : call = .freePages (4096 * first) count)
      (live : s.ended = false) (some_ : 0 < count) (mine : r.owner = .pages)
      (all : r.asked = 0 ∧ pages = count ∨
        first = r.first ∧ count = r.asked ∧ pages = r.count ∧ count ≤ pages)
      (changed : Changed room s s' r ⟨first, pages, .free, .free, 0⟩) : Did room s call s' .done
  /-- It freed a block. -/
  | freePool (r : Run) (s' : State) (e : call = .freePool (4096 * r.first))
      (live : s.ended = false) (mine : r.owner = .block)
      (changed : Changed room s s' r ⟨r.first, r.count, .free, .free, 0⟩) : Did room s call s' .done
  /-- It ended boot services. -/
  | exit (e : call = .exit s.key) (live : s.ended = false) :
      Did room s call { s with ended := true } .done

theorem step_did (h : Good room s) (call : Call) :
    Did room s call (step room s call).1 (step room s call).2 := by
  unfold step
  split
  next e => exact .refused _ (by simp [e])
  next live =>
    have live : s.ended = false := by simpa using live
    have no : ∀ why : Refusal, why ≠ .ended → Did room s call s (.refused why) :=
      fun why hw => .refused why (by simp [hw, live])
    split
    next kind place count =>
      split
      case isFalse => exact no _ (by simp)
      next c =>
        rcases give_did (place := place) (failure := missing place) h
          (pages_sound c.1 c.2) with ⟨why, hw, e⟩ | ⟨s', first, e, g, p⟩
        · rw [e]; refine no _ ?_
          rcases hw with rfl | rfl
          · cases place <;> simp [missing]
          · simp
        · rw [e]; exact .pages kind place count first s' rfl live (Nat.pos_of_ne_zero c.2) g p
    next kind bytes =>
      split
      case isFalse => exact no _ (by simp)
      next c =>
        rcases give_did (place := .any) (failure := .outOfResources) h
          (block_sound (size := max bytes 1) c (by omega)) with ⟨why, hw, e⟩ | ⟨s', first, e, g, p⟩
        · simp only; rw [e]; refine no _ ?_
          rcases hw with rfl | rfl <;> simp
        · simp only; rw [e]; exact .block kind bytes first s' rfl live g
    next address count =>
      simp only
      split
      case isFalse => exact no _ (by simp)
      next c =>
        split
        next => exact no _ (by simp)
        next i r e =>
          obtain ⟨hr, g⟩ := found_in e
          simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at g
          have sr := h.sound r hr
          have low := sr.low
          have ea : address = 4096 * (address / 4096) := by omega
          have notRuntime : r.asked = 0 → r.kind.isRuntime ≠ true := fun a k => by
            have := (sr.large g.1 (by rw [runtime_grain k]; decide)).1; omega
          split
          next a0 =>
            split
            case isFalse => exact no _ (by simp)
            next fits =>
              rcases change_did (reply := .done)
                (new := ⟨address / 4096, count, .free, .free, 0⟩) h e
                (free_sound (by omega) (by omega)) ⟨g.2.1, fits, .inl a0⟩
                (fun k => absurd k (notRuntime a0)) with x | ⟨s', x, y⟩
              · rw [State.free, x]; exact no _ (by simp)
              · rw [State.free, x]
                exact .freePages _ count count r s' (by rw [← ea]) live (by omega) g.1
                  (.inl ⟨a0, rfl⟩) y
          next a1 =>
            split
            case isFalse => exact no _ (by simp)
            next whole =>
              have big := sr.large g.1 fun x => a1 (sr.small g.1 x)
              rcases change_did (reply := .done) (new := ⟨r.first, r.count, .free, .free, 0⟩) h e
                (free_sound sr.full low) ⟨Nat.le_refl _, Nat.le_refl _, .inr ⟨rfl, rfl⟩⟩
                (fun _ => ⟨rfl, rfl⟩) with x | ⟨s', x, y⟩
              · rw [State.free, x]; exact no _ (by simp)
              · rw [State.free, x]
                refine .freePages r.first count r.count r s' ?_ live (by omega) g.1
                  (.inr ⟨rfl, whole.2, rfl, ?_⟩) y
                · rw [← whole.1, ← ea]
                · omega
    next address =>
      split
      next => exact no _ (by simp)
      next i r e =>
        obtain ⟨hr, g⟩ := found_in e
        simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at g
        have sr := h.sound r hr
        rcases change_did (reply := .done) (new := ⟨r.first, r.count, .free, .free, 0⟩) h e
          (free_sound sr.full sr.low) ⟨Nat.le_refl _, Nat.le_refl _, .inr ⟨rfl, rfl⟩⟩
          (fun _ => ⟨rfl, rfl⟩) with x | ⟨s', x, y⟩
        · rw [State.free, x]; exact no _ (by simp)
        · rw [State.free, x]; exact .freePool r s' (by rw [g.2]) live g.1 y
    next key =>
      split
      case isFalse => exact no _ (by simp)
      next e => exact .exit (by rw [e]) live

theorem step_good (h : Good room s) (call : Call) : Good room (step room s call).1 := by
  have d := step_did h call
  generalize (step room s call).1 = s' at d
  generalize (step room s call).2 = reply at d
  cases d with
  | refused => exact h
  | pages _ _ _ _ _ _ _ _ g => obtain ⟨r, -, c⟩ := g.changed; exact c.good
  | block _ _ _ _ _ _ g => obtain ⟨r, -, c⟩ := g.changed; exact c.good
  | freePages _ _ _ _ _ _ _ _ _ _ c => exact c.good
  | freePool _ _ _ _ _ c => exact c.good
  | exit => exact ⟨h.sound, h.ordered, h.neat, h.fits, h.key⟩

end LeanBoot.Spec.MemoryMap

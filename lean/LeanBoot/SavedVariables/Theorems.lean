-- SPDX-License-Identifier: MIT
import LeanBoot.Authenticode.Theorems
import LeanBoot.SavedVariables.Refinement
import LeanBoot.Variables.Theorems

/-!
# Variables on a disk: what the specification keeps
-/

namespace LeanBoot.Spec.SavedVariables

open LeanBoot.Spec.Variables
open LeanBoot.Core.Variables (encodeAll encodeAll_length total_append total_cons total_nil total_length ofNat_nat
  size_pos)
open LeanBoot.SavedVariables (Disk Copy Starts)

variable {room : Nat} {all : Bool}

/-! ## The store after some writes -/

/-- What every store has that calls lead to. -/
structure Whole (room : Nat) (s : State) : Prop where
  /-- The variables fit, and no two have the same name. -/
  good : Good room s
  /-- None is too large, and each holds something. -/
  each : ∀ e ∈ s.entries, e.size ≤ largest room ∧ e.data ≠ []

theorem fresh_whole : Whole room fresh := ⟨fresh_good room, fun _ h => nomatch h⟩

theorem write_whole {s : State} (h : Whole room s) (more : Bool) (new : Entry) :
    Whole room (write room s more new).1 := by
  refine ⟨write_good h.good more new, ?_⟩
  have other : ∀ e ∈ s.entries.filter fun e => !e.is new.vendor new.name, e.size ≤ largest room ∧ e.data ≠ [] :=
    fun e he => h.each e (List.mem_filter.mp he).1
  unfold write
  split
  next => exact h.each
  next =>
    unfold place
    dsimp only
    split
    next => split <;> first | exact other | exact h.each
    next =>
      split
      next => exact h.each
      next hd =>
        split
        next => exact h.each
        next =>
          generalize (if more = true then
            (Option.map (fun x => x.data) (List.find? (fun x => x.is new.vendor new.name) s.entries)).getD []
            else []) = before
          split
          next => exact h.each
          next f =>
            intro e he
            rcases List.mem_append.mp he with he | he
            · exact other e he
            · cases List.mem_singleton.mp he
              exact ⟨Nat.le_of_not_lt fun x => f (.inl x), by simp [hd]⟩

theorem close_whole {s : State} (h : Whole room s) : Whole room s.close := ⟨⟨h.good.fits, h.good.once⟩, h.each⟩

theorem lasts_readable {e : Entry} (h : lasts all e = true) : ¬ e.attributes.toNat / 2 % 4 = 0 := by
  have := (of_decide_eq_true h).1
  rcases this with a | ⟨-, a⟩ <;> rw [a] <;> decide

/-- Writing a variable of a new name puts it at the end. -/
theorem write_new {l : List Entry} {e : Entry} (h : Whole room ⟨l ++ [e], false⟩) (k : lasts all e = true) :
    (write room ⟨l, false⟩ false e).1 = ⟨l ++ [e], false⟩ := by
  have ⟨z, d⟩ := h.each e (by simp)
  have f := h.good.fits
  have o := h.good.once
  have no : ∀ x ∈ l, x.is e.vendor e.name = false := fun x hx => by
    rw [Bool.eq_false_iff]
    intro i
    dsimp only at o
    rw [List.map_append, List.nodup_append] at o
    exact o.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_singleton.mpr rfl) (is_iff.mp i)
  have none_ : l.find? (·.is e.vendor e.name) = none := List.find?_eq_none.mpr fun x hx => by simp [no x hx]
  have all_ : (l.filter fun x => !x.is e.vendor e.name) = l := List.filter_eq_self.mpr fun x hx => by simp [no x hx]
  have r := lasts_readable k
  dsimp only at f
  rw [total_append, total_cons, total_nil] at f
  unfold write place State.forbids removes
  simp only [none_, all_, d, r, Bool.false_eq_true, ite_false, or_self, Option.any_none, List.nil_append]
  have no : ¬ (largest room < e.size ∨ capacity room < total l + e.size) := by omega
  exact congrArg Prod.fst (ite_eq_right no)

/-- A store with only the variables that last. -/
def kept (all : Bool) (s : State) : State := ⟨s.entries.filter (lasts all), false⟩

theorem whole_sub {l l' : List Entry} {x y : Bool} (h : Whole room ⟨l, x⟩) (s : l'.Sublist l) : Whole room ⟨l', y⟩ := by
  have t : total l' ≤ total l := by
    have := h.good; clear h
    induction s with
    | slnil => exact Nat.le_refl _
    | cons a _ ih => rw [total_cons]; exact Nat.le_trans (ih ⟨by have := this.fits; simp only [total_cons] at *; omega,
        (List.nodup_cons.mp this.once).2⟩) (Nat.le_add_left _ _)
    | cons_cons a _ ih => rw [total_cons, total_cons]; exact Nat.add_le_add_left (ih ⟨by have := this.fits; simp only [total_cons] at *; omega,
        (List.nodup_cons.mp this.once).2⟩) _
  exact ⟨⟨Nat.le_trans t h.good.fits, h.good.once.sublist (s.map _)⟩, fun e he => h.each e (s.subset he)⟩

theorem kept_whole {s : State} (h : Whole room s) : Whole room (kept all s) := by
  obtain ⟨l, x⟩ := s
  exact whole_sub h List.filter_sublist

/-- Writing all variables of a store that last into an empty one gives a store with just those. -/
theorem refill_eq {s : State} (h : Whole room s) : refill room all fresh s.entries = kept all s := by
  have go : ∀ (l front : List Entry), Whole room ⟨front ++ l, false⟩ → (∀ e ∈ l, lasts all e = true) →
      l.foldl (fun s e => (write room s false e).1) ⟨front, false⟩ = ⟨front ++ l, false⟩ := by
    intro l
    induction l with
    | nil => intro front _ _; simp
    | cons e l ih =>
      intro front h k
      have a : front ++ e :: l = (front ++ [e]) ++ l := by simp
      rw [a] at h ⊢
      rw [List.foldl_cons, write_new (whole_sub h (List.sublist_append_left _ _)) (k e List.mem_cons_self)]
      exact ih _ h fun x hx => k x (List.mem_cons_of_mem _ hx)
  have := go _ [] (kept_whole (all := all) h) fun e he => (List.mem_filter.mp he).2
  rw [List.nil_append] at this
  exact this

theorem kept_kept (s : State) : kept all (kept all s) = kept all s := by
  unfold kept; simp

theorem write_mem {s : State} {new e : Entry} (h : e ∈ (write room s false new).1.entries) :
    e ∈ s.entries ∨ e = new := by
  rcases write_changes room s false new with ⟨a, -⟩ | ⟨-, -, ⟨-, a⟩ | ⟨-, -, whole, w, -, a⟩⟩ <;> rw [a] at h
  · exact .inl h
  · exact .inl (mem_others.mp h).1
  · rcases List.mem_append.mp h with h | h
    · exact .inl (mem_others.mp h).1
    · cases List.mem_singleton.mp h
      exact .inr (by rw [w]; simp)

theorem refill_whole {s : State} (h : Whole room s) (l : List Entry) : Whole room (refill room all s l) := by
  unfold refill
  generalize l.filter (lasts all) = l
  induction l generalizing s with
  | nil => exact h
  | cons e l ih => exact ih (write_whole h false e)

theorem refill_lasts (l : List Entry) : ∀ e ∈ (refill room all fresh l).entries, lasts all e = true := by
  unfold refill
  have k : ∀ e ∈ l.filter (lasts all), lasts all e = true := fun e he => (List.mem_filter.mp he).2
  generalize l.filter (lasts all) = l at k
  have go : ∀ (l : List Entry) (s : State), (∀ e ∈ l, lasts all e = true) → (∀ e ∈ s.entries, lasts all e = true) →
      ∀ e ∈ (l.foldl (fun s e => (write room s false e).1) s).entries, lasts all e = true := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons x l ih =>
      exact fun s hl hs => ih _ (fun e he => hl e (List.mem_cons_of_mem _ he)) fun e he =>
        (write_mem he).elim (hs e) fun h => h ▸ hl x List.mem_cons_self
  exact go l fresh k fun _ h => nomatch h

/-! ## Reading a copy -/

theorem read_congr {a b : Copy} (h : ∀ i, i < room + 3 → a i = b i) (big : 0 < room) : read room a = read room b := by
  unfold read
  dsimp only
  rw [h 2 (by omega)]
  split
  next => rfl
  next c =>
    have : ((List.range ((b 2).toNat + 2)).map fun i => a (1 + i)) = (List.range ((b 2).toNat + 2)).map fun i => b (1 + i) :=
      List.map_congr_left fun i hi => h _ (by have := List.mem_range.mp hi; omega)
    rw [this, h 0 (by omega), h 1 (by omega)]

/-- What is read from a copy is what was written there, whatever comes after it. -/
theorem read_image {copy : Copy} {number : UInt64} {l : List Entry} (small : room < 2 ^ 60) (fits : total l ≤ room)
    (h : Starts copy (image number l)) : read room copy = some (number, l) := by
  have len : (image number l).length = total l + 3 := by simp [image, covered]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have used : (copy 2).toNat = total l := by rw [h2]; exact ofNat_nat (by omega)
  have words : ((List.range (total l + 2)).map fun i => copy (1 + i)) = covered number l := by
    refine List.ext_getElem (by simp [covered]) fun i a b => ?_
    have := h (1 + i) (by simp [covered] at b; omega)
    rw [List.getElem_map, List.getElem_range, this]
    simp only [image, Nat.add_comm 1 i, List.getElem_cons_succ]
  unfold read
  dsimp only
  rw [used, ite_eq_right (by omega), words, ite_eq_left (show copy 0 = sum (covered number l) from h0)]
  show (decode _ (encodeAll l)).map _ = _
  rw [Core.SavedVariables.decode_encode (by have := total_length l; omega) (by omega), h1]
  rfl

theorem read_some {copy : Copy} {r : UInt64 × List Entry} (h : read room copy = some r) :
    r.1 = copy 1 ∧ total r.2 ≤ room := by
  unfold read at h
  dsimp only at h
  split at h
  next => cases h
  next c =>
    split at h
    next =>
      obtain ⟨l, d, rfl⟩ := Option.map_eq_some_iff.mp h
      have := congrArg List.length (Core.SavedVariables.decode_some d)
      simp at this
      exact ⟨rfl, by dsimp only; omega⟩
    next => cases h

/-! ## Which copy is taken -/

/-- What is made of a copy that is taken. -/
def taken (room : Nat) (all second : Bool) (r : UInt64 × List Entry) : State × Place :=
  (refill room all fresh r.2, ⟨!second, r.1 + 1⟩)

theorem load_eq (d : Disk) : load room all d =
    match read room (d.copy !newer (d.first 1) (d.second 1)) with
    | some r => taken room all (!newer (d.first 1) (d.second 1)) r
    | none => match read room (d.copy (newer (d.first 1) (d.second 1))) with
      | some r => taken room all (newer (d.first 1) (d.second 1)) r
      | none => (fresh, ⟨false, 1⟩) := rfl

theorem load_none {d : Disk} (h : ∀ b, read room (d.copy b) = none) : load room all d = (fresh, ⟨false, 1⟩) := by
  rw [load_eq, h, h]

theorem load_only {d : Disk} {b : Bool} {r : UInt64 × List Entry} (h : read room (d.copy b) = some r)
    (o : (newer (d.first 1) (d.second 1)) = !b ∨ read room (d.copy !b) = none) :
    load room all d = taken room all b r := by
  rw [load_eq]
  generalize newer (d.first 1) (d.second 1) = one at o
  cases b <;> cases one <;> simp_all

theorem load_cases (d : Disk) : ((∀ b, read room (d.copy b) = none) ∧ load room all d = (fresh, ⟨false, 1⟩)) ∨
    ∃ b r, read room (d.copy b) = some r ∧ load room all d = taken room all b r := by
  by_cases h : ∀ b, read room (d.copy b) = none
  · exact .inl ⟨h, load_none h⟩
  · right
    rw [load_eq]
    generalize newer (d.first 1) (d.second 1) = one
    cases a : read room (d.copy !one) with
    | some r => exact ⟨_, r, a, rfl⟩
    | none =>
      cases a' : read room (d.copy one) with
      | some r => exact ⟨_, r, a', rfl⟩
      | none => exact absurd (fun b => by cases b <;> cases one <;> simp_all) h

@[simp] theorem copy_put (d : Disk) (b : Bool) (c : Copy) : (d.put b c).copy b = c := by cases b <;> rfl

@[simp] theorem copy_put_other (d : Disk) (b : Bool) (c : Copy) : (d.put b c).copy (!b) = d.copy (!b) := by
  cases b <;> rfl

theorem after_next (n : UInt64) : newer (n + 1) n = true ∧ newer n (n + 1) = false := by
  have a : n + 1 - n = 1 := by rw [← UInt64.toNat_inj]; simp only [UInt64.toNat_sub, UInt64.toNat_add]; have := n.toNat_lt; simp; omega
  have b : n - (n + 1) = 0xffffffffffffffff := by
    rw [← UInt64.toNat_inj]; simp only [UInt64.toNat_sub, UInt64.toNat_add]; have := n.toNat_lt; simp; omega
  unfold newer
  rw [a, b]
  exact ⟨rfl, rfl⟩

/-- A copy that was written where the next one goes is the one that is taken. -/
theorem load_put {d : Disk} {copy : Copy} {l : List Entry}
    (h : read room copy = some ((load room all d).2.number, l)) (one : copy 1 = (load room all d).2.number) :
    load room all (d.put (load room all d).2.second copy) =
      (refill room all fresh l, ⟨!(load room all d).2.second, (load room all d).2.number + 1⟩) := by
  rcases load_cases (room := room) (all := all) d with ⟨no, e⟩ | ⟨b, r, hr, e⟩
  · rw [e] at h ⊢
    exact load_only (b := false) (d := d.put false copy) h (.inr (no true))
  · have n := (read_some hr).1
    rw [e] at h one ⊢
    simp only [taken] at h one ⊢
    refine load_only (b := !b) (d := d.put (!b) copy) (by rw [copy_put]; exact h) (.inl ?_)
    have k := after_next r.1
    cases b
    · show newer (d.first 1) (copy 1) = false
      rw [one, show d.first 1 = r.1 from n.symm]; exact k.2
    · show newer (copy 1) (d.second 1) = true
      rw [one, show d.second 1 = r.1 from n.symm]; exact k.1

/-- One that is not good, in that place, changes nothing. -/
theorem load_cut {d : Disk} {copy : Copy} (h : read room copy = none) :
    load room all (d.put (load room all d).2.second copy) = load room all d := by
  rcases load_cases (room := room) (all := all) d with ⟨no, e⟩ | ⟨b, r, hr, e⟩
  · rw [e]
    refine load_none fun b => ?_
    cases b
    · exact h
    · exact no true
  · rw [e]
    refine load_only (b := b) (d := d.put (!b) copy) ?_ (.inr (by rw [copy_put]; exact h))
    have := copy_put_other d (!b) copy
    rw [Bool.not_not] at this
    exact (congrArg _ this).trans hr

end LeanBoot.Spec.SavedVariables

/-!
# Variables on a disk: the promises
-/

namespace LeanBoot.Core.SavedVariables

open LeanBoot.Spec.Variables
open LeanBoot.Spec.SavedVariables (Place Whole refill image kept)
open LeanBoot.Core.Variables
open LeanBoot.SavedVariables (Disk Copy Starts Value Call Machine Kind)

/-! ## What the firmware does with the calls -/

/-- Writes a variable to a store with the linked call. No caller can hold 2^64 bytes. -/
noncomputable def put (c : Variables.Sizes) (s : State) (more : Bool) (e : Entry) : State × Answer :=
  if h : e.name.length < 2 ^ 64 ∧ e.data.length < 2 ^ 64 then
    let m := (Ask.set (inputOf e.name h.1) (inputOf e.data h.2) e.vendor.1 e.vendor.2 e.attributes more).run (c.hold s)
    (state m, answer m)
  else (s, .full)

/-- Writes to a store each variable that lasts in some words, from place `p` on, one after the other. It is done with
the variables of a store, and with those of a copy. -/
noncomputable def carry (c : Variables.Sizes) (all : Bool) : (most : Nat) → (p : UInt64) → Mem c.words → State → State
  | 0, _, _, s => s
  | most + 1, p, m, s =>
    let m := next c.words (if all then 1 else 0) p m
    if m.read 4 = 1 then
      match entry m (m.read 1) with
      | some e => carry c all most (m.read 6) m (put c s false e).1
      | none => s
    else s

/-- An empty store. -/
noncomputable def begun (c : Variables.Sizes) : State := state (start c.words (c.mem fun _ => 0))

/-- The memory with a copy from a disk in it. -/
noncomputable def laid (c : Variables.Sizes) (copy : Copy) : Mem c.words := c.mem fun j => if j < 29 then 0 else copy (j - 29)

/-- What the firmware makes of a disk. It looks at the two numbers, then at the copy that seems newer, and at the other
one if that is not good. -/
noncomputable def load (c : Variables.Sizes) (all : Bool) (disk : Disk) : State × Place :=
  let one := (newer c.words (c.mem fun j => if j = 0 then disk.first 1 else disk.second 1)).read 0 == 1
  let look := fun second : Bool => check c.words (laid c (disk.copy second))
  let take := fun second : Bool =>
    let m := look second
    (carry c all (room c.words + 1) 0 m (begun c), Place.mk (!second) (m.read 30 + 1))
  if (look !one).read 0 = 1 then take !one
  else if (look one).read 0 = 1 then take one
  else (begun c, ⟨false, 1⟩)

/-- How the firmware saves a store. -/
noncomputable def save (c : Variables.Sizes) (all : Bool) (place : Place) (s : State) : Bool × List UInt64 × Place :=
  let b := carry c all (room c.words + 1) 0 (c.hold s) (begun c)
  (place.second, written (stamp c.words place.number (c.hold b)), ⟨!place.second, place.number + 1⟩)

theorem begun_eq (c : Variables.Sizes) : begun c = fresh := (start_did _).1.state_eq c.real

theorem put_eq (c : Variables.Sizes) {s : State} (g : Good (room c.words) s) (more : Bool) {e : Entry}
    (hn : e.name.length < 2 ^ 64) (hd : e.data.length < 2 ^ 64) : put c s more e = write (room c.words) s more e := by
  have q := set_did c.real (hold_at c g) g (inputOf e.name hn) (inputOf e.data hd) e.vendor.1 e.vendor.2
    e.attributes more
  rw [bytesOf_input, bytesOf_input] at q
  unfold put
  rw [dite_eq_left ⟨hn, hd⟩]
  exact Prod.ext (q.state.state_eq c.real) q.answer

theorem small_entry {c : Variables.Sizes} {l : List Entry} (h : total l ≤ room c.words) {e : Entry} (he : e ∈ l) :
    e.name.length < 2 ^ 64 ∧ e.data.length < 2 ^ 64 := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem he
  have r := c.real
  unfold Real at r
  rw [total_append, total_cons] at h
  unfold Entry.size wordsFor room at h
  omega

theorem carry_eq (c : Variables.Sizes) (all : Bool) : ∀ (most : Nat) {front l : List Entry} {p : UInt64} {m : Mem c.words}
    {s : State}, In m (front ++ l) → p.toNat = total front → l.length < most → Good (room c.words) s →
      carry c all most p m s = refill (room c.words) all s l := by
  intro most
  induction most with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ most ih =>
    intro front l p m s h hp hl g
    obtain ⟨k, -, f⟩ := next_did c.real h hp all
    unfold carry
    dsimp only
    generalize next c.words (if all then 1 else 0) p m = m' at k f
    have h' : In m' (front ++ l) :=
      h.same (k 2 (by decide) (by decide) (by decide) (by decide)) fun j _ =>
        k j (by omega) (by omega) (by omega) (by omega)
    rcases f with ⟨z, no⟩ | ⟨pre, e, post, rfl, one, at_, after, g', no⟩
    · rw [z, ite_eq_right (by decide)]
      unfold refill
      rw [List.filter_eq_nil_iff.mpr fun x hx => by rw [no x hx]; simp]
      rfl
    · have i1 : In m' ((front ++ pre) ++ e :: post) := by rw [List.append_assoc]; exact h'
      have i2 : In m' ((front ++ pre ++ [e]) ++ post) := by simpa using h'
      have fits := h.fits
      have small := small_entry (c := c) fits (e := e) (by simp)
      rw [one, ite_eq_left rfl, (i1.var (by rw [at_, total_append])).entry_eq c.real]
      dsimp only
      rw [put_eq c g false small.1 small.2, ih i2 (by rw [after]; simp; omega) (by simp at hl; omega) (write_good g _ _)]
      unfold refill
      have none_ : pre.filter (Spec.SavedVariables.lasts all) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by rw [no x hx]; simp
      rw [List.filter_append, none_, List.nil_append, List.filter_cons_of_pos g', List.foldl_cons]

theorem laid_read (c : Variables.Sizes) (copy : Copy) (big : 0 < room c.words) :
    Spec.SavedVariables.read (room c.words) (shown (laid c copy)) = Spec.SavedVariables.read (room c.words) copy := by
  refine Spec.SavedVariables.read_congr (fun i hi => ?_) big
  show (c.mem _).read (29 + i) = _
  unfold room at hi big
  rw [mem_all, ite_eq_left (by omega), ite_eq_right (by omega)]
  congr 1; omega

theorem load_eq (c : Variables.Sizes) (big : 0 < room c.words) (all : Bool) (disk : Disk) :
    load c all disk = Spec.SavedVariables.load (room c.words) all disk := by
  have w := c.enough
  have ones : ((newer c.words (c.mem fun j => if j = 0 then disk.first 1 else disk.second 1)).read 0 == 1) =
      Spec.SavedVariables.newer (disk.first 1) (disk.second 1) := by
    have := (newer_did (c.mem fun j => if j = 0 then disk.first 1 else disk.second 1)).1
    rw [mem_all c _ 0, mem_all c _ 1, ite_eq_left (show 0 < c.words.toNat by omega),
      ite_eq_left (show 1 < c.words.toNat by omega), ite_eq_left rfl, ite_eq_right Nat.one_ne_zero] at this
    rw [this]
    cases Spec.SavedVariables.newer (disk.first 1) (disk.second 1) <;> decide
  have look : ∀ b, Checked (laid c (disk.copy b)) (check c.words (laid c (disk.copy b)))
      (Spec.SavedVariables.read (room c.words) (disk.copy b)) := fun b => by
    have := check_did c.real (laid c (disk.copy b))
    rwa [laid_read c _ big] at this
  have take : ∀ b r, Spec.SavedVariables.read (room c.words) (disk.copy b) = some r →
      (check c.words (laid c (disk.copy b))).read 0 = 1 ∧
      (carry c all (room c.words + 1) 0 (check c.words (laid c (disk.copy b))) (begun c),
        Place.mk (!b) ((check c.words (laid c (disk.copy b))).read 30 + 1)) =
          Spec.SavedVariables.taken (room c.words) all b r := fun b r h => by
    obtain ⟨a, n, st⟩ := (look b).good r.1 r.2 h
    have := total_length r.2
    have : total r.2 ≤ room c.words := st.entries.fits
    rw [n, begun_eq, carry_eq c all _ (front := []) (l := r.2) st.entries rfl (by omega) (fresh_good _)]
    exact ⟨a, rfl⟩
  have none_ : ∀ b, Spec.SavedVariables.read (room c.words) (disk.copy b) = none →
      ¬ (check c.words (laid c (disk.copy b))).read 0 = 1 := fun b h => by
    rw [(look b).bad h]; decide
  unfold load
  dsimp only
  rw [ones, Spec.SavedVariables.load_eq]
  generalize Spec.SavedVariables.newer (disk.first 1) (disk.second 1) = one
  cases a : Spec.SavedVariables.read (room c.words) (disk.copy !one) with
  | some r => rw [ite_eq_left (take _ r a).1, (take _ r a).2]
  | none =>
    rw [ite_eq_right (none_ _ a)]
    cases b : Spec.SavedVariables.read (room c.words) (disk.copy one) with
    | some r => rw [ite_eq_left (take _ r b).1, (take _ r b).2]
    | none => rw [ite_eq_right (none_ _ b), begun_eq]

theorem save_eq (c : Variables.Sizes) (all : Bool) (place : Place) {s : State} (h : Whole (room c.words) s) :
    save c all place s = Spec.SavedVariables.save (room c.words) all place s := by
  have at_ := (hold_at c h.good).entries
  have := total_length s.entries
  have := at_.fits
  unfold save Spec.SavedVariables.save
  dsimp only
  rw [begun_eq, carry_eq c all _ (front := []) (l := s.entries) at_ rfl (by omega) (fresh_good _),
    written_eq (hold_at c (Spec.SavedVariables.refill_whole Spec.SavedVariables.fresh_whole s.entries).good).entries]

/-! ## The store with its disk -/

/-- The variable that a call names. -/
def entryOf (name : Name) (value : Value) : Entry := ⟨name.1, name.2, value.attributes, value.data⟩

/-- What the start of a disk says, by the linked call. No caller can hold 2^64 bytes. -/
noncomputable def kindOf (b : Bytes) : Kind :=
  if b.size < 2 ^ 64 then
    let answer := kinder.running ⟨.ofNat b.size, 32, by decide⟩ (b.byte, fun _ => 0)
    if answer = 1 then .ours else if answer = 2 then .blank else .foreign
  else Spec.SavedVariables.kind b

/-- The store that runs, with its disk. With `all`, the variables that only programs before the operating system can
read are kept too. -/
noncomputable def keeper (c : Variables.Sizes) (all : Bool) : Machine Name where
  Store := State
  start s := s = begun c
  step s
    | .write name value => ((put c s false (entryOf name value)).1, (put c s false (entryOf name value)).2 = .done)
    | .append name value => ((put c s true (entryOf name value)).1, (put c s true (entryOf name value)).2 = .done)
    | .exit => (state (Ask.close.run (c.hold s)), true)
  read s name := (s.entries.find? (·.is name.1 name.2)).map fun e => ⟨e.attributes, e.data⟩
  lasts name value := Spec.SavedVariables.lasts all (entryOf name value)
  kind := kindOf
  good copy := (check c.words (laid c copy)).read 0 == 1
  Place := Place
  load := load c all
  save := save c all
  most := capacity (room c.words) + 3

theorem put_whole (c : Variables.Sizes) {s : State} (h : Whole (room c.words) s) (more : Bool) (e : Entry) :
    Whole (room c.words) (put c s more e).1 := by
  by_cases f : e.name.length < 2 ^ 64 ∧ e.data.length < 2 ^ 64
  · rw [put_eq c h.good more f.1 f.2]; exact Spec.SavedVariables.write_whole h more e
  · unfold put; rw [dite_eq_right f]; exact h

theorem reach_whole {c : Variables.Sizes} {all : Bool} {s : State}
    (h : LeanBoot.Reachable (keeper c all).start (keeper c all).step s) : Whole (room c.words) s := by
  induction h with
  | start e => rw [show _ = begun c from e, begun_eq]; exact Spec.SavedVariables.fresh_whole
  | step call _ ih =>
    cases call with
    | write => exact put_whole c ih _ _
    | append => exact put_whole c ih _ _
    | exit =>
      show Whole _ (state (Ask.close.run (c.hold _)))
      rw [show state (Ask.close.run (c.hold _)) = _ from (close_did (hold_at c ih.good)).1.state_eq c.real]
      exact Spec.SavedVariables.close_whole ih

theorem refill_reach (c : Variables.Sizes) (all : Bool) {l : List Entry} (h : total l ≤ room c.words) :
    LeanBoot.Reachable (keeper c all).start (keeper c all).step (refill (room c.words) all fresh l) := by
  unfold refill
  have small : ∀ e ∈ l.filter (Spec.SavedVariables.lasts all), e.name.length < 2 ^ 64 ∧ e.data.length < 2 ^ 64 := fun e he =>
    small_entry h (List.mem_filter.mp he).1
  generalize l.filter (Spec.SavedVariables.lasts all) = l at small
  have go : ∀ (l : List Entry) (s : State), (∀ e ∈ l, e.name.length < 2 ^ 64 ∧ e.data.length < 2 ^ 64) →
      LeanBoot.Reachable (keeper c all).start (keeper c all).step s →
        LeanBoot.Reachable (keeper c all).start (keeper c all).step
          (l.foldl (fun s e => (write (room c.words) s false e).1) s) := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons e l ih =>
      intro s hl hs
      refine ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ?_
      have := hl e List.mem_cons_self
      have q := put_eq c (reach_whole hs).good false this.1 this.2
      have := LeanBoot.Reachable.step (.write (e.vendor, e.name) ⟨e.attributes, e.data⟩) hs
      have w : ((keeper c all).step s (.write (e.vendor, e.name) ⟨e.attributes, e.data⟩)).1 = (put c s false e).1 := rfl
      rw [w, q] at this
      exact this
  exact go l fresh small (.start (begun_eq c).symm)

theorem find_kept {all : Bool} {l : List Entry} (once : (l.map Entry.key).Nodup) (name : Name) :
    ((l.filter (Spec.SavedVariables.lasts all)).find? (·.is name.1 name.2)).map (fun e => (⟨e.attributes, e.data⟩ : Value)) =
      ((l.find? (·.is name.1 name.2)).map fun e => (⟨e.attributes, e.data⟩ : Value)).filter
        fun value => Spec.SavedVariables.lasts all (entryOf name value) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.nodup_cons] at once
    have i := ih once.2
    by_cases c : e.is name.1 name.2 = true
    · have k := is_iff.mp c
      have same : entryOf name ⟨e.attributes, e.data⟩ = e := by
        cases e; cases k; rfl
      have no : l.find? (·.is name.1 name.2) = none := List.find?_eq_none.mpr fun x hx h =>
        once.1 (k ▸ is_iff.mp h ▸ List.mem_map_of_mem hx)
      rw [no] at i
      rw [List.find?_cons_of_pos (p := fun e : Entry => e.is name.1 name.2) c]
      by_cases g : Spec.SavedVariables.lasts all e = true
      · rw [List.filter_cons_of_pos g, List.find?_cons_of_pos (p := fun e : Entry => e.is name.1 name.2) c]
        simp [Option.filter, same, g]
      · rw [List.filter_cons_of_neg g, i]
        simp [Option.filter, same, g]
    · rw [List.find?_cons_of_neg (p := fun e : Entry => e.is name.1 name.2) c, ← i]
      by_cases g : Spec.SavedVariables.lasts all e = true
      · rw [List.filter_cons_of_pos g, List.find?_cons_of_neg (p := fun e : Entry => e.is name.1 name.2) c]
      · rw [List.filter_cons_of_neg g]

/-- What was saved in the place that the last start named is what the next start finds. -/
theorem saved_found (c : Variables.Sizes) (big : 0 < room c.words) (all : Bool) (d : Disk) {s : State} {copy : Copy}
    (w : Whole (room c.words) s) (h : Starts copy (save c all (load c all d).2 s).2.1) :
    load c all (d.put (save c all (load c all d).2 s).1 copy) = (kept all s, (save c all (load c all d).2 s).2.2) := by
  have k := Spec.SavedVariables.kept_whole (all := all) w
  have small : room c.words < 2 ^ 60 := by have := c.real; unfold Real at this; unfold room; omega
  have fits : total (kept all s).entries ≤ room c.words := Nat.le_trans k.good.fits (Nat.sub_le _ _)
  rw [save_eq c all _ w, load_eq c big] at h ⊢
  simp only [Spec.SavedVariables.save, Spec.SavedVariables.refill_eq w] at h ⊢
  have rd := Spec.SavedVariables.read_image small fits h
  have one : copy 1 = (Spec.SavedVariables.load (room c.words) all d).2.number :=
    h 1 (by simp [image, Spec.SavedVariables.covered])
  rw [load_eq c big, Spec.SavedVariables.load_put rd one, Spec.SavedVariables.refill_eq k,
    Spec.SavedVariables.kept_kept]

theorem kindOf_eq (b : Bytes) : kindOf b = Spec.SavedVariables.kind b := by
  unfold kindOf
  by_cases c : b.size < 2 ^ 64
  · have s : kinder.specification ⟨.ofNat b.size, 32, by decide⟩ (b.byte, fun _ => 0) =
        kindNumber (Spec.SavedVariables.kind b) := by
      have same : Spec.SavedVariables.kind (DeviceTree.bytes b.size b.byte) = Spec.SavedVariables.kind b := by
        have size : (DeviceTree.bytes b.size b.byte).size = b.size := rfl
        have sl : (DeviceTree.bytes b.size b.byte).slice 0 b.size = b.slice 0 b.size :=
          List.map_congr_left fun j hj => by
            have := List.mem_range.mp hj
            exact ite_eq_left (show 0 + j < b.size by omega)
        unfold Spec.SavedVariables.kind
        rw [size, sl]
        by_cases h : 24 ≤ b.size
        · rw [Authenticode.bytes_little (by omega), Authenticode.bytes_little (by omega),
            Authenticode.bytes_little (by omega)]
        · simp only [h, false_and, ite_false]
      simp only [kinder]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt c, same]
    rw [ite_eq_left c]
    dsimp only
    rw [kinder_kept.equal, s]
    cases Spec.SavedVariables.kind b <;> rfl
  · rw [ite_eq_right c]

theorem keeper_kept (c : Variables.Sizes) (big : 0 < room c.words) (all : Bool) :
    LeanBoot.SavedVariables.Promise (keeper c all) where
  saved_loads d s copy r h := by
    have w := reach_whole r
    have q := saved_found c big all d w h
    show ((load c all (d.put (save c all (load c all d).2 s).1 copy)).2 = _) ∧
      ∀ name : Name, ((load c all (d.put (save c all (load c all d).2 s).1 copy)).1.entries.find?
        (·.is name.1 name.2)).map (fun e => (⟨e.attributes, e.data⟩ : Value)) = _
    rw [q]
    exact ⟨rfl, fun name => find_kept w.good.once name⟩
  cut_keeps d s copy h := by
    have bad : Spec.SavedVariables.read (room c.words) copy = none := by
      have q := check_did c.real (laid c copy)
      rw [laid_read c _ big] at q
      cases x : Spec.SavedVariables.read (room c.words) copy with
      | none => rfl
      | some r =>
        have := (q.good r.1 r.2 x).1
        simp only [keeper] at h
        rw [this] at h; cases h
    show load c all (d.put (load c all d).2.second copy) = load c all d
    rw [load_eq c big, load_eq c big]
    exact Spec.SavedVariables.load_cut bad
  loads_usable d := by
    show LeanBoot.Reachable _ _ (load c all d).1
    rw [load_eq c big]
    rcases Spec.SavedVariables.load_cases (room := room c.words) (all := all) d with ⟨-, e⟩ | ⟨b, r, hr, e⟩
    · rw [e]; exact .start (begun_eq c).symm
    · rw [e]; exact refill_reach c all (Spec.SavedVariables.read_some hr).2
  loads_lasting d name value h := by
    have h : ((load c all d).1.entries.find? (·.is name.1 name.2)).map (fun e => (⟨e.attributes, e.data⟩ : Value)) =
      some value := h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    have k := is_iff.mp (List.find?_some (p := fun e : Entry => e.is name.1 name.2) he)
    have mem := List.mem_of_find?_eq_some he
    have same : entryOf name ⟨e.attributes, e.data⟩ = e := by cases e; cases k; rfl
    show Spec.SavedVariables.lasts all (entryOf name ⟨e.attributes, e.data⟩) = true
    rw [same]
    rw [load_eq c big] at mem
    rcases Spec.SavedVariables.load_cases (room := room c.words) (all := all) d with ⟨-, q⟩ | ⟨b, r, hr, q⟩
    · rw [q] at mem; cases mem
    · rw [q] at mem; exact Spec.SavedVariables.refill_lasts _ e mem
  copy_fits p s r := by
    have w := reach_whole r
    have k := (Spec.SavedVariables.kept_whole (all := all) w).good.fits
    show (save c all p s).2.1.length ≤ capacity (room c.words) + 3
    rw [save_eq c all p w]
    simp only [Spec.SavedVariables.save, Spec.SavedVariables.refill_eq w]
    simp [image, Spec.SavedVariables.covered]; exact k
  blank_right b := by
    show kindOf b = .blank ↔ _
    rw [kindOf_eq, ← zeros_iff]
    unfold Spec.SavedVariables.kind
    split
    next h =>
      refine ⟨nofun, fun z => ?_⟩
      have z := (zeros_iff _ _).mp z
      have := h.2.2.2
      simp only [Bytes.little, z 16 (by omega), z 17 (by omega), z 18 (by omega), z 19 (by omega), z 20 (by omega),
        z 21 (by omega), z 22 (by omega), z 23 (by omega)] at this
      exact absurd this (by decide)
    next =>
      split
      next h => exact ⟨fun _ => h, fun _ => rfl⟩
      next h => exact ⟨nofun, fun z => absurd z h⟩
  ours_right b := by
    show kindOf b = .ours ↔ _
    rw [kindOf_eq]
    unfold Spec.SavedVariables.kind
    split
    next h => exact ⟨fun _ => h, fun _ => rfl⟩
    next h =>
      refine ⟨fun x => ?_, fun x => absurd x h⟩
      split at x <;> cases x

end LeanBoot.Core.SavedVariables

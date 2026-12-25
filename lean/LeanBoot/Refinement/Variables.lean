-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Calls
import LeanBoot.Refinement.Variables.Add
import LeanBoot.Refinement.Variables.Safe
import LeanBoot.Refinement.Variables.Shut

/-!
# Variables: the core that runs keeps the promises

First each linked call beside its specification, and then the store as a machine. The words are the
firmware's own. So an input of the core is a whole life: what the words held at first, the calls so
far, and one more, with any numbers.
-/

namespace LeanBoot.Core.Variables

open LeanBoot.Spec.Variables
open Mem (word put)

variable {n d w : UInt64} {m m' : Mem w} {p : UInt64} {e : Entry}

/-! ## Reading the words -/

/-- The words hold this state. -/
structure At (m : Mem w) (s : State) : Prop where
  /-- The variables. -/
  entries : In m s.entries
  /-- Word 3 says whether boot services have ended. -/
  ended : m.read 3 = if s.ended then 1 else 0

theorem in_unique (r : Real w) : ∀ {l l' : List Entry}, In m l → In m l' → l = l' := by
  suffices h : ∀ (l l' front : List Entry), In m (front ++ l) → In m (front ++ l') → l = l' from
    fun {l l'} a b => h l l' [] a b
  intro l
  induction l with
  | nil =>
    intro l' front a b
    have := a.used.symm.trans b.used
    cases l' with
    | nil => rfl
    | cons e l' =>
      have := size_pos e
      simp only [List.append_nil, total_append, total_cons] at *; omega
  | cons e l ih =>
    intro l' front a b
    have same := a.used.symm.trans b.used
    cases l' with
    | nil =>
      have := size_pos e
      simp only [List.append_nil, total_append, total_cons] at *; omega
    | cons e' l' =>
      have lt := room_lt w
      have f := a.fits
      rw [total_append] at f
      have hp : (UInt64.ofNat (total front)).toNat = total front := ofNat_nat (by omega)
      have := (a.var hp).unique r (b.var hp)
      subst this
      rw [ih l' (front ++ [e]) (by simpa using a) (by simpa using b)]

theorem at_unique (r : Real w) {s s' : State} (h : At m s) (h' : At m s') : s = s' := by
  obtain ⟨l, x⟩ := s; obtain ⟨l', x'⟩ := s'
  have a := in_unique r h.entries h'.entries
  have b := h.ended.symm.trans h'.ended
  dsimp only at a b
  subst a
  cases x <;> cases x' <;> first | rfl | (simp at b)

open Classical in
/-- The state that the words hold. There is one at most (`at_unique`). -/
noncomputable def state (m : Mem w) : State := if h : ∃ s, At m s then h.choose else fresh

open Classical in
/-- The variable at `p`. There is one at most (`Var.unique`). -/
noncomputable def entry (m : Mem w) (p : UInt64) : Option Entry :=
  if h : ∃ e, Var m p e then some h.choose else none

theorem At.state_eq (r : Real w) {s : State} (h : At m s) : state m = s := by
  have x : ∃ s, At m s := ⟨s, h⟩
  unfold state
  rw [dite_eq_left x]
  exact at_unique r x.choose_spec h

theorem Var.entry_eq (r : Real w) (v : Var m p e) : entry m p = some e := by
  have x : ∃ e, Var m p e := ⟨e, v⟩
  unfold entry
  rw [dite_eq_left x, x.choose_spec.unique r v]

/-! ## The calls -/

/-- What the status in word 0 says. -/
noncomputable def answer (m : Mem w) : Answer :=
  if m.read 0 = 0 then .done
  else if m.read 0 = 1 then .missing
  else if m.read 0 = 2 then .different
  else if m.read 0 = 3 then .full
  else .ended

/-- The most rounds of one call. -/
def callRounds (w : UInt64) : Nat := 3 * room w + 2

theorem At.seen {s : State} (h : At m s) : seen m = s.shows := by
  funext e
  unfold Variables.seen State.shows
  rw [h.ended]
  cases s.ended <;> simp

theorem At.put {s : State} (h : At m s) {i v : UInt64} (c : i.toNat < 32) (n2 : i.toNat ≠ 2)
    (n3 : i.toNat ≠ 3) : At (Mem.put m i v c) s := by
  refine ⟨h.entries.same ?_ fun j hj => ?_, ?_⟩
  · rw [Mem.read_put]; exact ite_eq_right (Ne.symm n2)
  · rw [Mem.read_put]; exact ite_eq_right (by omega)
  · rw [Mem.read_put]; exact (ite_eq_right (Ne.symm n3)).trans h.ended

theorem Searched.at {front l : List Entry} {good : Entry → Bool} (f : Searched m m' front l good)
    {s : State} (h : At m s) : At m' s :=
  ⟨f.in h.entries, (f.keeps 3 (by decide) (by decide) (by decide)).trans h.ended⟩

/-- What a write leaves. -/
structure Did (m m' : Mem w) (after : State × Answer) : Prop where
  /-- The state. -/
  state : At m' after.1
  /-- The answer. -/
  answer : answer m' = after.2
  /-- The rounds are few. -/
  rounds : m'.rounds ≤ m.rounds + callRounds w

theorem answer_put (v : UInt64) : answer (put m 0 v) = if v = 0 then .done else if v = 1 then .missing
    else if v = 2 then .different else if v = 3 then .full else .ended := by
  unfold answer
  have : (put m 0 v).read 0 = v := by rw [Mem.read_put]; exact ite_eq_left rfl
  rw [this]

theorem others_eq {pre post : List Entry} (once : ((pre ++ e :: post).map Entry.key).Nodup) {v : Id}
    {name : List UInt8} (k : e.is v name = true) :
    (pre ++ e :: post).filter (fun e => !e.is v name) = pre ++ post := by
  have key := is_iff.mp k
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at once
  have a : ∀ x ∈ pre, (!x.is v name) = true := fun x hx => by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, is_iff]
    exact fun h => once.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self ..) (h.trans key.symm)
  have b : ∀ x ∈ post, (!x.is v name) = true := fun x hx => by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, is_iff]
    exact fun h => once.2.1.1 (key.trans h.symm ▸ List.mem_map_of_mem hx)
  rw [List.filter_append, List.filter_cons, k, List.filter_eq_self.mpr a, List.filter_eq_self.mpr b]
  simp

theorem find_eq {pre post : List Entry} {q : Entry → Bool} (k : q e = true)
    (no : ∀ x ∈ pre, q x = false) : (pre ++ e :: post).find? q = some e := by
  rw [List.find?_append, List.find?_eq_none.mpr (fun x hx => by rw [no x hx]; simp), List.find?_cons, k]
  rfl

/-- The part of a write that makes the new variable. -/
theorem change_did (r : Real w) {l : List Entry} (h : At m ⟨l, false⟩)
    (once : (l.map Entry.key).Nodup) (cap : total l ≤ capacity (room w))
    (t : Input n) (u : Input d) {a b attributes more found p : UInt64}
    (fnd : found = 0 ∧ (∀ e ∈ l, e.is (a, b) (bytesOf t) = false) ∨
      ∃ pre e post, l = pre ++ e :: post ∧ found = 1 ∧ p.toNat = total pre ∧
        e.is (a, b) (bytesOf t) = true ∧ ∀ x ∈ pre, x.is (a, b) (bytesOf t) = false)
    (whole : Entry) (hw : whole = ⟨(a, b), bytesOf t, attributes,
      (if more = 1 then ((l.find? (·.is (a, b) (bytesOf t))).map (·.data)).getD [] else []) ++
        bytesOf u⟩) :
    ∃ m', change t u a b attributes more found p m = m' ∧
      m'.rounds ≤ m.rounds + 2 * room w ∧
      if largest (room w) < whole.size ∨
          capacity (room w) < total (l.filter fun e => !e.is (a, b) (bytesOf t)) + whole.size then
        At m' ⟨l, false⟩ ∧ answer m' = .full
      else At m' ⟨(l.filter fun e => !e.is (a, b) (bytesOf t)) ++ [whole], false⟩ ∧
        answer m' = .done := by
  have r' : w.toNat < 2 ^ 56 := r
  have two : (2 : UInt64).toNat = 2 := rfl
  have three : (3 : UInt64).toNat = 3 := rfl
  have hr : (w - 32).toNat = room w := last_eq m
  have hl : (share w).toNat = largest (room w) := by
    unfold share largest
    simp only [UInt64.toNat_div, hr, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have lr : largest (room w) ≤ room w := by unfold largest; omega
  have rw_ : room w < 2 ^ 56 := by unfold room; omega
  have hu : (word m 2).toNat = total l := by rw [Mem.word_eq, two]; exact h.entries.used
  -- what is there already
  obtain ⟨old, was, l', hold, hwas, hfrom, hlen, hdata, hrest⟩ : ∃ (old was : UInt64) (l' : List UInt8),
      (if found = 1 ∧ more = 1 then load m (p + 3) else 0) = old ∧
      (if found = 1 then sizeAt m p else 0) = was ∧
      (Bytes m (p + 5 + wordsOf n).toNat l' ∧
        (l' = [] ∨ (p + 5 + wordsOf n).toNat + wordsFor l'.length ≤ total l)) ∧
      (old.toNat = l'.length ∧ l'.length < 2 ^ 59) ∧
      l' = (if more = 1 then ((l.find? (·.is (a, b) (bytesOf t))).map (·.data)).getD [] else []) ∧
      total (l.filter fun e => !e.is (a, b) (bytesOf t)) + was.toNat = total l := by
    rcases fnd with ⟨rfl, no⟩ | ⟨pre, e, post, rfl, rfl, hp, k, no⟩
    · refine ⟨0, 0, [], ite_eq_right (by simp), ite_eq_right (by simp),
        ⟨fun j hj => by simp [wordsFor] at hj, .inl rfl⟩, ⟨rfl, by simp⟩, ?_, ?_⟩
      · rw [List.find?_eq_none.mpr fun x hx => by rw [no x hx]; simp]; simp
      · rw [List.filter_eq_self.mpr fun x hx => by rw [no x hx]; rfl]; rfl
    · have v := h.entries.var hp
      have fits := h.entries.fits
      have key := is_iff.mp k
      have nm : e.name = bytesOf t := congrArg Prod.snd key
      have sz := v.size r
      have i := v.inside
      have dl := v.data_lt r
      have nl : e.name.length = n.toNat := by rw [nm, bytesOf_length]
      have sz' : e.size = 5 + wordsFor n.toNat + wordsFor e.data.length := by rw [← nl]; rfl
      have wn : (wordsOf n).toNat = wordsFor n.toNat := wordsOf_eq (by unfold wordsFor at sz'; omega)
      have p5 : (p + 5).toNat = p.toNat + 5 := plus (by rw [five_eq]; omega)
      have pn : (p + 5 + wordsOf n).toNat = p.toNat + 5 + wordsFor n.toNat := by
        rw [plus (by omega), p5, wn]
      have tot : total (pre ++ post) + (sizeAt m p).toNat = total (pre ++ e :: post) := by
        rw [sz, total_append, total_append, total_cons]; omega
      rw [others_eq once k, find_eq k no]
      by_cases c : more = 1
      · refine ⟨_, _, e.data, ite_eq_left ⟨rfl, c⟩, ite_eq_left rfl, ⟨fun j hj => ?_, .inr ?_⟩,
          ⟨by rw [v.dataLength, ofNat_nat (by omega)], dl⟩, by rw [ite_eq_left c]; rfl, tot⟩
        · rw [pn, ← nl]; exact v.fields.data j hj
        · rw [pn, total_append, total_cons]; omega
      · exact ⟨_, _, [], ite_eq_right fun h => c h.2, ite_eq_left rfl,
          ⟨fun j hj => by simp [wordsFor] at hj, .inl rfl⟩, ⟨rfl, by simp⟩,
          by rw [ite_eq_right c], tot⟩
  refine ⟨_, rfl, ?_⟩
  unfold change
  rw [hold, hwas]
  dsimp only
  rw [← hdata] at hw
  have ws : whole.size = 5 + wordsFor n.toNat + wordsFor (l'.length + d.toNat) := by
    rw [hw]; simp [Entry.size]
  have refused : (put m 0 3).rounds ≤ m.rounds + 2 * room w ∧
      At (put m 0 3) ⟨l, false⟩ ∧ answer (put m 0 3) = .full :=
    ⟨by rw [Mem.rounds_put]; exact Nat.le_add_right _ _, h.put (by decide) (by decide) (by decide),
      by rw [answer_put]; rfl⟩
  have hn8 : (n / 8).toNat = n.toNat / 8 := by
    simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have hd8 : (d / 8).toNat = d.toNat / 8 := by
    simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  by_cases c1 : w < n / 8 ∨ w < d / 8
  · rw [ite_eq_left c1]
    rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, hn8, hd8] at c1
    refine ⟨refused.1, ?_⟩
    rw [ite_eq_left (.inl (by unfold room wordsFor at *; omega))]
    exact refused.2
  · rw [ite_eq_right c1]
    rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, hn8, hd8, not_or] at c1
    have wn : (wordsOf n).toNat = wordsFor n.toNat := wordsOf_eq (by omega)
    have od : (old + d).toNat = l'.length + d.toNat := by rw [plus (by omega), hlen.1]
    have wd : (wordsOf (old + d)).toNat = wordsFor (l'.length + d.toNat) := by
      rw [wordsOf_eq (by omega), od]
    have wl1 : wordsFor n.toNat ≤ 2 ^ 58 := by unfold wordsFor; omega
    have wl2 : wordsFor (l'.length + d.toNat) ≤ 2 ^ 58 := by unfold wordsFor; omega
    have size_ : (5 + wordsOf n + wordsOf (old + d)).toNat = whole.size := by
      have : (5 + wordsOf n).toNat = 5 + wordsFor n.toNat := by
        rw [plus (by rw [five_eq]; omega), five_eq, wn]
      rw [plus (by omega), this, wd, ws]
    have capE : (w - 32 - share w).toNat = capacity (room w) := by
      rw [less (by omega), hr, hl]; rfl
    have capr : capacity (room w) + largest (room w) = room w := by unfold capacity; omega
    have tl : total l ≤ room w := h.entries.fits
    have left_ : (word m 2 - was + (5 + wordsOf n + wordsOf (old + d))).toNat =
        total (l.filter fun e => !e.is (a, b) (bytesOf t)) + whole.size := by
      have : (word m 2 - was).toNat = total (l.filter fun e => !e.is (a, b) (bytesOf t)) := by
        rw [less (by omega)]; omega
      rw [plus (by omega), this, size_]
    have same : (share w < 5 + wordsOf n + wordsOf (old + d) ∨
        w - 32 - share w < word m 2 - was + (5 + wordsOf n + wordsOf (old + d))) ↔
        (largest (room w) < whole.size ∨ capacity (room w) <
          total (l.filter fun e => !e.is (a, b) (bytesOf t)) + whole.size) := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, size_, hl, capE, left_]
    by_cases c2 : largest (room w) < whole.size ∨ capacity (room w) <
        total (l.filter fun e => !e.is (a, b) (bytesOf t)) + whole.size
    · rw [ite_eq_left (same.mpr c2), ite_eq_left c2]
      exact refused
    · rw [ite_eq_right fun h => c2 (same.mp h), ite_eq_right c2]
      rw [not_or] at c2
      obtain ⟨a1, a2, a3⟩ := add_did (l := l) h.entries t u (a := a) (b := b) (attributes := attributes) hlen.1
        hfrom.1 hfrom.2 (by omega) (by omega) (by omega) (by rw [← hw]; omega)
      rw [← hw] at a1
      generalize add t u a b attributes (p + 5 + wordsOf n) old m = m1 at a1 a2 a3
      have e3 : m1.read 3 = 0 := (a2 3 (by decide) (by decide)).trans h.ended
      rcases fnd with ⟨rfl, no⟩ | ⟨pre, e, post, rfl, rfl, hp, k, no⟩
      · rw [ite_eq_right (show ¬ (0 : UInt64) = 1 by decide),
          List.filter_eq_self.mpr fun x hx => by rw [no x hx]; rfl]
        have at1 : At m1 ⟨l ++ [whole], false⟩ := ⟨a1, e3⟩
        exact ⟨by rw [Mem.rounds_put]; omega, at1.put (by decide) (by decide) (by decide),
          by rw [answer_put]; rfl⟩
      · rw [ite_eq_left rfl, others_eq once k]
        rw [List.append_assoc, List.cons_append] at a1
        obtain ⟨s1, s2, s3⟩ := shut_did r a1 hp
        have at1 : At (shut p m1) ⟨pre ++ post ++ [whole], false⟩ :=
          ⟨by simpa using s1, (s2 3 (by decide) (by decide)).trans e3⟩
        refine ⟨?_, at1.put (by decide) (by decide) (by decide), by rw [answer_put]; rfl⟩
        rw [Mem.rounds_put]
        rw [others_eq once k, total_append] at c2
        rw [total_append, total_cons, total_nil] at s3
        omega

theorem set_did (r : Real w) {s : State} (h : At m s) (g : Good (room w) s) (t : Input n) (u : Input d)
    (a b attributes : UInt64) (more : Bool) :
    Did m (set t u a b attributes (if more then 1 else 0) m)
      (write (room w) s more ⟨(a, b), bytesOf t, attributes, bytesOf u⟩) := by
  have fits := h.entries.fits
  have three : (3 : UInt64).toNat = 3 := rfl
  have few : ∀ {x}, x ≤ m.rounds → x ≤ m.rounds + callRounds w := fun h =>
    Nat.le_trans h (Nat.le_add_right _ _)
  unfold set write
  rw [Mem.word_eq, three, h.ended]
  dsimp only
  by_cases en : s.ended = true
  · rw [en, ite_eq_left (by simp), ite_eq_left rfl]
    exact ⟨h.put (by decide) (by decide) (by decide), by rw [answer_put]; rfl,
      few (by rw [Mem.rounds_put]; exact Nat.le_refl _)⟩
  have en : s.ended = false := by simpa using en
  rw [en, ite_eq_right (c := (if false = true then (1 : UInt64) else 0) ≠ 0) (by simp),
    ite_eq_right (c := false = true) (by simp)]
  have f := seek_did r h.entries t a b
  have good : (fun e : Entry => e.is (a, b) (bytesOf t) && seen m e) = (·.is (a, b) (bytesOf t)) := by
    funext e; rw [h.seen]; simp [State.shows, en]
  rw [good] at f
  have h1 := f.at h
  have rs := f.rounds
  have fnd := f.found
  generalize seek t a b m = m1 at f h1 rs fnd
  have cr : callRounds w = 3 * room w + 2 := rfl
  have dn : d = 0 ↔ bytesOf u = [] := by
    rw [← List.length_eq_zero_iff, bytesOf_length, ← UInt64.toNat_inj]; rfl
  have at4 : attributes / 2 % 4 = 0 ↔ attributes.toNat / 2 % 4 = 0 := by
    rw [← UInt64.toNat_inj]
    simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have mz : (if more = true then (1 : UInt64) else 0) = 0 ↔ (!more) = true := by cases more <;> simp
  have m1' : (if more = true then (1 : UInt64) else 0) = 1 ↔ more = true := by cases more <;> simp
  have w4 : word m1 4 = m1.read 4 := Mem.word_eq ..
  have w1 : word m1 1 = m1.read 1 := Mem.word_eq ..
  rw [w4, w1]
  have h1' : At m1 ⟨s.entries, false⟩ := ⟨h1.entries, by rw [h1.ended, en]⟩
  have back : s = ⟨s.entries, false⟩ := by rw [← en]
  simp only [mz, dn, at4]
  by_cases c1 : (!more) = true ∧ (bytesOf u = [] ∨ attributes.toNat / 2 % 4 = 0)
  · rw [ite_eq_left c1, ite_eq_left c1]
    rcases fnd with ⟨z, no⟩ | ⟨pre, e, post, l, z, hp, k, no⟩
    · rw [ite_eq_right (by rw [z]; decide),
        List.find?_eq_none.mpr fun x hx => by rw [no x hx]; simp, ite_eq_right (by simp)]
      exact ⟨h1.put (by decide) (by decide) (by decide), by rw [answer_put]; rfl,
        by rw [Mem.rounds_put]; omega⟩
    · have once := g.once
      have used := h1'.entries
      rw [l] at used once fits rs ⊢
      rw [ite_eq_left z, find_eq k no, ite_eq_left (c := (some e).isSome = true) rfl, others_eq once k]
      obtain ⟨s1, s2, s3⟩ := shut_did r used (by simpa using hp)
      have at1 : At (shut (m1.read 1) m1) ⟨pre ++ post, false⟩ :=
        ⟨s1, (s2 3 (by decide) (by decide)).trans h1'.ended⟩
      refine ⟨at1.put (by decide) (by decide) (by decide), by rw [answer_put]; rfl, ?_⟩
      rw [Mem.rounds_put]
      rw [total_append, total_cons] at fits rs
      omega
  rw [ite_eq_right c1, ite_eq_right c1]
  by_cases c2 : bytesOf u = []
  · rw [ite_eq_left c2, ite_eq_left c2]
    exact ⟨h1.put (by decide) (by decide) (by decide), by rw [answer_put]; rfl,
      by rw [Mem.rounds_put]; omega⟩
  rw [ite_eq_right c2, ite_eq_right c2]
  have same : (m1.read 4 = 1 ∧ load m1 (m1.read 1 + 4) ≠ attributes) ↔
      ((s.entries.find? (·.is (a, b) (bytesOf t))).any (·.attributes ≠ attributes)) = true := by
    rcases fnd with ⟨z, no⟩ | ⟨pre, e, post, l, z, hp, k, no⟩
    · rw [z, List.find?_eq_none.mpr fun x hx => by rw [no x hx]; simp]; simp
    · have used := h1'.entries
      rw [l] at used
      rw [l, find_eq k no, (used.var (by simpa using hp)).attributes]; simp [z]
  by_cases c3 : m1.read 4 = 1 ∧ load m1 (m1.read 1 + 4) ≠ attributes
  · rw [ite_eq_left c3, ite_eq_left (same.mp c3)]
    exact ⟨h1.put (by decide) (by decide) (by decide), by rw [answer_put]; rfl,
      by rw [Mem.rounds_put]; omega⟩
  rw [ite_eq_right c3, ite_eq_right fun h => c3 (same.mpr h)]
  obtain ⟨m2, e2, r2, q⟩ := change_did r h1' g.once g.fits t u (a := a) (b := b)
    (attributes := attributes) (more := if more = true then 1 else 0) (found := m1.read 4)
    (p := m1.read 1) (fnd.imp_right fun ⟨pre, e, post, l, z, hp, k, no⟩ =>
      ⟨pre, e, post, l, z, by simpa using hp, k, no⟩) _ rfl
  rw [e2]
  simp only [m1'] at q
  generalize hw : (⟨(a, b), bytesOf t, attributes, (if more = true then
    ((s.entries.find? (·.is (a, b) (bytesOf t))).map (·.data)).getD [] else []) ++ bytesOf u⟩ : Entry) =
      whole at q ⊢
  by_cases c : largest (room w) < whole.size ∨ capacity (room w) <
      total (s.entries.filter fun e => !e.is (a, b) (bytesOf t)) + whole.size
  · rw [ite_eq_left c] at q ⊢
    exact ⟨back ▸ q.1, q.2, by omega⟩
  · rw [ite_eq_right c] at q ⊢
    exact ⟨q.1, q.2, by omega⟩

/-- What the caller reads after `lean_boot_variables_find`. -/
noncomputable def found (m : Mem w) : Option Entry := if m.read 0 = 0 then entry m (m.read 1) else none

/-- What the caller reads after `lean_boot_variables_next`. -/
noncomputable def following (m : Mem w) : Option (Option Entry) :=
  if m.read 0 = 0 then some (if m.read 4 = 1 then entry m (m.read 1) else none) else none

theorem find_did (r : Real w) {s : State} (h : At m s) (t : Input n) (a b : UInt64) :
    At (find t a b m) s ∧ found (find t a b m) = s.find (a, b) (bytesOf t) ∧
      (find t a b m).rounds ≤ m.rounds + callRounds w := by
  have f := seek_did r h.entries t a b
  rw [h.seen] at f
  have h1 := f.at h
  have rs := f.rounds
  have fnd := f.found
  have fits := h.entries.fits
  unfold find
  dsimp only
  generalize seek t a b m = m1 at f h1 rs fnd
  have h2 : ∀ v, At (put m1 0 v) s := fun v => h1.put (by decide) (by decide) (by decide)
  have w4 : word m1 4 = m1.read 4 := Mem.word_eq ..
  refine ⟨h2 _, ?_, by rw [Mem.rounds_put]; unfold callRounds; omega⟩
  rw [w4]
  unfold found State.find
  have z0 : ∀ v, (put m1 0 v).read 0 = v := fun v => by rw [Mem.read_put]; exact ite_eq_left rfl
  have z1 : ∀ v, (put m1 0 v).read 1 = m1.read 1 := fun v => by
    rw [Mem.read_put]; exact ite_eq_right (by decide)
  rw [z0, z1]
  rcases fnd with ⟨z, no⟩ | ⟨pre, e, post, l, z, hp, k, no⟩
  · rw [z, ite_eq_right (by decide),
      List.find?_eq_none.mpr fun x hx => by rw [no x hx]; simp]
  · rw [z, ite_eq_left rfl, ite_eq_left rfl]
    have used := (h2 0).entries
    rw [l] at used ⊢
    rw [(used.var (by simpa using hp)).entry_eq r]
    exact (find_eq (q := fun e => e.is (a, b) (bytesOf t) && s.shows e) k no).symm

theorem next_did (r : Real w) {s : State} (h : At m s) (t : Input n) (a b : UInt64) :
    At (next t a b m) s ∧ following (next t a b m) = s.next (a, b) (bytesOf t) ∧
      (next t a b m).rounds ≤ m.rounds + callRounds w := by
  have lt := room_lt w
  have fits := h.entries.fits
  have hz : ∀ (m1 : Mem w) (v : UInt64), (put m1 0 v).read 0 = v := fun m1 v => by
    rw [Mem.read_put]; exact ite_eq_left rfl
  have ho : ∀ (m1 : Mem w) (v : UInt64) (j : Nat), j ≠ 0 → (put m1 0 v).read j = m1.read j :=
    fun m1 v j hj => by rw [Mem.read_put]; exact ite_eq_right hj
  -- the first one after `front`
  have after : ∀ (m1 : Mem w) (front l : List Entry) (p : UInt64), At m1 s → s.entries = front ++ l →
      p.toNat = total front → At (put (skip p m1) 0 0) s ∧
        following (put (skip p m1) 0 0) = some (l.find? s.shows) ∧
        (put (skip p m1) 0 0).rounds ≤ m1.rounds + total l + 1 := by
    intro m1 front l p h1 e hp
    have f := skip_did r (e ▸ h1.entries) hp
    rw [h1.seen] at f
    have h2 := f.at h1
    have rs := f.rounds
    have fnd := f.found
    generalize skip p m1 = m2 at f h2 rs fnd
    have h3 : At (put m2 0 0) s := h2.put (by decide) (by decide) (by decide)
    refine ⟨h3, ?_, by rw [Mem.rounds_put]; exact rs⟩
    unfold following
    rw [hz, ite_eq_left rfl, ho _ _ _ (by decide), ho _ _ _ (by decide)]
    rcases fnd with ⟨z, no⟩ | ⟨pre, x, post, l', z, hp, k, no⟩
    · rw [z, ite_eq_right (by decide), List.find?_eq_none.mpr fun x hx => by rw [no x hx]; simp]
    · have used := h3.entries
      rw [e, l', ← List.append_assoc] at used
      rw [z, ite_eq_left rfl, l', find_eq k no,
        (used.var (by rw [hp, total_append])).entry_eq r]
  have n0 : n = 0 ↔ bytesOf t = [] := by
    rw [← List.length_eq_zero_iff, bytesOf_length, ← UInt64.toNat_inj]; rfl
  unfold next State.next
  by_cases c : n = 0
  · rw [ite_eq_left c, ite_eq_left (n0.mp c)]
    obtain ⟨q1, q2, q3⟩ := after m [] s.entries 0 h rfl rfl
    exact ⟨q1, q2, by unfold callRounds; omega⟩
  · rw [ite_eq_right c, ite_eq_right fun h => c (n0.mpr h)]
    have f := seek_did r h.entries t a b
    rw [h.seen] at f
    have h1 := f.at h
    have rs := f.rounds
    have fnd := f.found
    dsimp only
    generalize seek t a b m = m1 at f h1 rs fnd
    have w4 : word m1 4 = m1.read 4 := Mem.word_eq ..
    have w1 : word m1 1 = m1.read 1 := Mem.word_eq ..
    rw [w4, w1]
    rcases fnd with ⟨z, no⟩ | ⟨pre, e, post, l, z, hp, k, no⟩
    · rw [ite_eq_right (by rw [z]; decide), List.findIdx?_eq_none_iff.mpr no]
      refine ⟨h1.put (by decide) (by decide) (by decide), ?_,
        by rw [Mem.rounds_put]; unfold callRounds; omega⟩
      unfold following
      rw [hz, ite_eq_right (by decide)]
    · have used := h1.entries
      rw [l] at used
      have hp : (m1.read 1).toNat = total pre := by simpa using hp
      have v := used.var hp
      have sz := v.size r
      have i := v.inside
      have at_ : s.entries.findIdx? (fun e => e.is (a, b) (bytesOf t) && s.shows e) = some pre.length := by
        rw [List.findIdx?_eq_some_iff_getElem]
        refine ⟨by rw [l]; simp, ?_, fun j hj => ?_⟩
        · simp only [l]; rw [List.getElem_append_right (Nat.le_refl _)]; simpa using k
        · simp only [l]; rw [List.getElem_append_left hj, no _ (List.getElem_mem hj)]; simp
      rw [ite_eq_left z, at_]
      obtain ⟨q1, q2, q3⟩ := after m1 (pre ++ [e]) post (m1.read 1 + sizeAt m1 (m1.read 1)) h1
        (by rw [l]; simp) (by rw [plus (by omega), sz, hp]; simp)
      rw [l, total_append, total_cons] at fits rs
      refine ⟨q1, ?_, by unfold callRounds; omega⟩
      rw [q2]
      simp [l]

theorem close_did {s : State} (h : At m s) : At (close w m) s.close ∧ (close w m).rounds = m.rounds := by
  refine ⟨⟨h.entries.same ?_ fun j hj => ?_, ?_⟩, rfl⟩ <;> unfold close <;> rw [Mem.read_put]
  · exact ite_eq_right (by decide)
  · exact ite_eq_right (by rw [show (3 : UInt64).toNat = 3 from rfl]; omega)
  · exact ite_eq_left rfl

theorem start_did (m : Mem w) : At (start w m) fresh ∧ (start w m).rounds = m.rounds := by
  refine ⟨⟨⟨?_, fun j hj => absurd hj (by simp [fresh, encodeAll]), Nat.zero_le _⟩, ?_⟩, rfl⟩
  · simp [start, fresh]
  · simp [start, fresh]

/-! ## Beside the specification -/

/-- A call in words and bytes. -/
inductive Ask where
  /-- `lean_boot_variables_set`. Its last number is 1 for `more`, and otherwise 0. -/
  | set {n d : UInt64} (name : Input n) (data : Input d) (a b attributes : UInt64) (more : Bool)
  /-- `lean_boot_variables_find`. -/
  | find {n : UInt64} (name : Input n) (a b : UInt64)
  /-- `lean_boot_variables_next`. -/
  | next {n : UInt64} (name : Input n) (a b : UInt64)
  /-- `lean_boot_variables_close`. -/
  | close

/-- What a call answers. -/
inductive Reply where
  /-- How a write ended. -/
  | wrote (answer : Answer)
  /-- The variable that was found. -/
  | found (entry : Option Entry)
  /-- The one after a name, if there is one with this name. -/
  | next (entry : Option (Option Entry))
  /-- Boot services have ended. -/
  | closed

/-- The linked call. -/
def Ask.run (m : Mem w) : Ask → Mem w
  | .set (n := n) (d := d) t u a b attributes more =>
    setCall n d w a b attributes (if more then 1 else 0) t u m
  | .find (n := n) t a b => findCall n w a b t m
  | .next (n := n) t a b => nextCall n w a b t m
  | .close => Variables.close w m

/-- How the caller reads the answer. -/
noncomputable def Ask.reads (m : Mem w) : Ask → Reply
  | .set .. => .wrote (answer m)
  | .find .. => .found (found m)
  | .next .. => .next (following m)
  | .close => .closed

/-- What the specification says. -/
def Ask.leads (room : Nat) (s : State) : Ask → State × Reply
  | .set t u a b attributes more =>
    let r := write room s more ⟨(a, b), bytesOf t, attributes, bytesOf u⟩
    (r.1, .wrote r.2)
  | .find t a b => (s, .found (s.find (a, b) (bytesOf t)))
  | .next t a b => (s, .next (s.next (a, b) (bytesOf t)))
  | .close => (s.close, .closed)

theorem Ask.did (r : Real w) {s : State} (h : At m s) (g : Good (room w) s) (a : Ask) :
    At (a.run m) (a.leads (room w) s).1 ∧ a.reads (a.run m) = (a.leads (room w) s).2 ∧
      (a.run m).rounds ≤ m.rounds + callRounds w ∧ Good (room w) (a.leads (room w) s).1 := by
  cases a with
  | set t u a b attributes more =>
    have q := set_did r h g t u a b attributes more
    exact ⟨q.state, congrArg Reply.wrote q.answer, q.rounds, write_good g _ _⟩
  | find t a b =>
    have q := find_did r h t a b
    exact ⟨q.1, congrArg Reply.found q.2.1, q.2.2, g⟩
  | next t a b =>
    have q := next_did r h t a b
    exact ⟨q.1, congrArg Reply.next q.2.1, q.2.2, g⟩
  | close =>
    have q := close_did h
    exact ⟨q.1, rfl, Nat.le_trans (Nat.le_of_eq q.2) (Nat.le_add_right _ _), ⟨g.fits, g.once⟩⟩

/-- How much memory the firmware keeps for the store. -/
structure Sizes where
  /-- In words. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat
  /-- And no more than a machine can have. -/
  real : Real words

/-- The words before anything was done. -/
def Sizes.mem (c : Sizes) (earlier : Nat → UInt64) : Mem c.words :=
  ⟨Array.ofFn fun i : Fin c.words.toNat => earlier i, by simp, c.enough, 0⟩

/-- What was done with the words so far. -/
structure Life where
  /-- What they held before. -/
  earlier : Nat → UInt64
  /-- The calls since the store was started. -/
  asked : List Ask

/-- The words after all the calls. -/
def Life.now (l : Life) (c : Sizes) : Mem c.words :=
  l.asked.foldl Ask.run (start c.words (c.mem l.earlier))

/-- The state that they should lead to. -/
def Life.leads (l : Life) (room : Nat) : State :=
  l.asked.foldl (fun s a => (a.leads room s).1) fresh

theorem asked_right (r : Real w) (l : List Ask) : ∀ {m : Mem w} {s : State}, At m s → Good (room w) s →
    At (l.foldl Ask.run m) (l.foldl (fun s a => (a.leads (room w) s).1) s) ∧
      Good (room w) (l.foldl (fun s a => (a.leads (room w) s).1) s) := by
  induction l with
  | nil => exact fun h g => ⟨h, g⟩
  | cons a l ih =>
    intro m s h g
    have q := a.did r h g
    exact ih q.1 q.2.2.2

theorem Life.right (l : Life) (c : Sizes) : At (l.now c) (l.leads (room c.words)) ∧
    Good (room c.words) (l.leads (room c.words)) :=
  asked_right c.real _ (start_did _).1 (fresh_good _)

/-- The four linked calls that use the store: one more of them after a whole life. -/
noncomputable def caller : LeanBoot.Core Sizes (Life × Ask) (State × Reply) where
  specification c x := x.2.leads (room c.words) (x.1.leads (room c.words))
  running c x := (state (x.2.run (x.1.now c)), x.2.reads (x.2.run (x.1.now c)))
  rounds c x := (x.2.run (x.1.now c)).rounds - (x.1.now c).rounds
  budget c := callRounds c.words

/-- The linked call `lean_boot_variables_start`. It has no loop. -/
noncomputable def starter : LeanBoot.Core Sizes (Nat → UInt64) State where
  specification _ _ := fresh
  running c earlier := state (start c.words (c.mem earlier))
  rounds c earlier := (start c.words (c.mem earlier)).rounds
  budget _ := 0

theorem caller_kept : caller.Promise where
  equal c x := by
    have l := x.1.right c
    have q := x.2.did c.real l.1 l.2
    exact Prod.ext (q.1.state_eq c.real) q.2.1
  bounded c x := by
    have l := x.1.right c
    have := (x.2.did c.real l.1 l.2).2.2.1
    simp only [caller]; omega

theorem starter_kept : starter.Promise where
  equal c _ := (start_did _).1.state_eq c.real
  bounded _ _ := Nat.le_of_eq (start_did _).2

/-! ## The core as a machine -/

/-- Words that hold a state. -/
def Sizes.hold (c : Sizes) (s : State) : Mem c.words :=
  c.mem fun j =>
    if j = 2 then .ofNat (total s.entries)
    else if j = 3 then if s.ended then 1 else 0
    else (encodeAll s.entries).getD (j - 32) 0

theorem hold_at (c : Sizes) {s : State} (g : Good (room c.words) s) : At (c.hold s) s := by
  have fits : total s.entries ≤ room c.words := Nat.le_trans g.fits (Nat.sub_le _ _)
  have enough := c.enough
  have lt := c.words.toNat_lt
  have f := fits
  unfold room at f
  have at_ : ∀ j, j < c.words.toNat → (c.hold s).read j =
      if j = 2 then .ofNat (total s.entries) else if j = 3 then if s.ended then 1 else 0
      else (encodeAll s.entries).getD (j - 32) 0 := by
    intro j hj
    simp only [Sizes.hold, Sizes.mem, Mem.read, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      dite_eq_left hj, Option.getD_some]
  refine ⟨⟨?_, fun j hj => ?_, fits⟩, ?_⟩
  · rw [at_ 2 (by omega), ite_eq_left rfl, ofNat_nat (by omega)]
  · have hj' := hj
    rw [encodeAll_length] at hj'
    rw [at_ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show 32 + 0 + j - 32 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  · rw [at_ 3 (by omega), ite_eq_right (by decide), ite_eq_left rfl]

/-- Bytes as an input. -/
def inputOf (l : List UInt8) (h : l.length < 2 ^ 64) : Input (.ofNat l.length) :=
  ⟨l.toArray, by rw [ofNat_nat h]; simp⟩

@[simp] theorem bytesOf_input (l : List UInt8) (h : l.length < 2 ^ 64) : bytesOf (inputOf l h) = l := by
  simp [bytesOf, inputOf]

/-- A write as the linked call. -/
def asking (more : Bool) (name : Name) (value : LeanBoot.Variables.Value) (hn : name.2.length < 2 ^ 64)
    (hd : value.data.length < 2 ^ 64) : Ask :=
  .set (inputOf name.2 hn) (inputOf value.data hd) name.1.1 name.1.2 (attributesOf value) more

/-- The store that runs. It starts with the linked call, and each step is a linked call on words that
hold the state, and so is a read. No program can pass 2^64 bytes, so there is nothing to run for a
call that does. The firmware ends boot services once, and so asks for it once. -/
noncomputable def table (c : Sizes) : LeanBoot.Variables.Machine Name where
  State := State
  start s := ∃ earlier, s = state (start c.words (c.mem earlier))
  step s
    | .write name value =>
      if h : name.2.length < 2 ^ 64 ∧ value.data.length < 2 ^ 64 then
        let m := (asking false name value h.1 h.2).run (c.hold s)
        (state m, answer m = .done)
      else (s, false)
    | .append name value =>
      if h : name.2.length < 2 ^ 64 ∧ value.data.length < 2 ^ 64 then
        let m := (asking true name value h.1 h.2).run (c.hold s)
        (state m, answer m = .done)
      else (s, false)
    | .exit => if s.ended then (s, false) else (state (Ask.close.run (c.hold s)), true)
  read s name :=
    if h : name.2.length < 2 ^ 64 then
      (found ((Ask.find (inputOf name.2 h) name.1.1 name.1.2).run (c.hold s))).map Entry.value
    else none
  ended := State.ended
  capacity := 8 * capacity (room c.words)

theorem asking_did (c : Sizes) {s : State} (g : Good (room c.words) s) (more : Bool) (name : Name)
    (value : LeanBoot.Variables.Value) (hn : name.2.length < 2 ^ 64) (hd : value.data.length < 2 ^ 64) :
    state ((asking more name value hn hd).run (c.hold s)) =
        (write (room c.words) s more (entryOf name value)).1 ∧
      answer ((asking more name value hn hd).run (c.hold s)) =
        (write (room c.words) s more (entryOf name value)).2 := by
  have q := set_did c.real (hold_at c g) g (inputOf name.2 hn) (inputOf value.data hd) name.1.1 name.1.2
    (attributesOf value) more
  rw [bytesOf_input, bytesOf_input] at q
  exact ⟨q.state.state_eq c.real, q.answer⟩

theorem table_step (c : Sizes) {s : State} (g : Good (room c.words) s)
    (call : LeanBoot.Variables.Call Name) :
    (table c).step s call = (model (room c.words)).step s call := by
  cases call with
  | write name value =>
    by_cases f : name.2.length < 2 ^ 64 ∧ value.data.length < 2 ^ 64
    · refine (dite_eq_left f).trans (Eq.trans ?_ (ite_eq_left (show Fits (.write name value) from f)).symm)
      have q := asking_did c g false name value f.1 f.2
      dsimp only
      rw [q.1, q.2]; rfl
    · exact (dite_eq_right f).trans (ite_eq_right (show ¬ Fits (.write name value) from f)).symm
  | append name value =>
    by_cases f : name.2.length < 2 ^ 64 ∧ value.data.length < 2 ^ 64
    · refine (dite_eq_left f).trans (Eq.trans ?_ (ite_eq_left (show Fits (.append name value) from f)).symm)
      have q := asking_did c g true name value f.1 f.2
      dsimp only
      rw [q.1, q.2]; rfl
    · exact (dite_eq_right f).trans (ite_eq_right (show ¬ Fits (.append name value) from f)).symm
  | exit =>
    refine Eq.trans ?_ (ite_eq_left (e := (s, false)) (show Fits .exit from trivial)).symm
    show (if s.ended = true then (s, false) else (state (Ask.close.run (c.hold s)), true)) =
      ((if s.ended = true then (s, Answer.ended) else (s.close, Answer.done)).1,
        decide ((if s.ended = true then (s, Answer.ended) else (s.close, Answer.done)).2 = .done))
    by_cases e : s.ended = true
    · simp only [ite_eq_left e]; rfl
    · simp only [ite_eq_right e]
      rw [(close_did (hold_at c g)).1.state_eq c.real |> (show state (Ask.close.run (c.hold s)) = _ from ·)]
      rfl

theorem table_read (c : Sizes) {s : State} (g : Good (room c.words) s) (name : Name) :
    (table c).read s name = s.read name := by
  by_cases f : name.2.length < 2 ^ 64
  · refine (dite_eq_left f).trans ?_
    have q := (find_did c.real (hold_at c g) (inputOf name.2 f) name.1.1 name.1.2).2.1
    rw [bytesOf_input] at q
    exact congrArg (Option.map Entry.value) q
  · refine (dite_eq_right f).trans ?_
    have : s.find name.1 name.2 = none := by
      unfold State.find
      rw [find_none]
      intro e he k
      have v : e.size ≤ total s.entries := by
        obtain ⟨pre, post, l⟩ := List.append_of_mem he
        rw [l, total_append, total_cons]; omega
      have := Nat.le_trans g.fits (Nat.sub_le _ _)
      have r := c.real
      unfold Real at r
      have nm : e.name = name.2 := congrArg Prod.snd k
      unfold Entry.size wordsFor room at *
      rw [nm] at v; omega
    unfold State.read; rw [this]; rfl

theorem table_reach (c : Sizes) {s : State} (h : LeanBoot.Reachable (table c).start (table c).step s) :
    LeanBoot.Reachable (model (room c.words)).start (model (room c.words)).step s := by
  induction h with
  | start e =>
    obtain ⟨earlier, rfl⟩ := e
    exact .start ((start_did _).1.state_eq c.real)
  | step call _ ih =>
    rw [table_step c (reach_good ih)]
    exact .step call ih

theorem table_kept (c : Sizes) : LeanBoot.Variables.Promise (table c) := by
  have k := model_kept (room c.words)
  have good : ∀ {s}, LeanBoot.Reachable (table c).start (table c).step s → Good (room c.words) s :=
    fun h => reach_good (table_reach c h)
  have eq : ∀ {s}, LeanBoot.Reachable (table c).start (table c).step s → ∀ call,
      (table c).step s call = (model (room c.words)).step s call := fun h => table_step c (good h)
  have rd : ∀ {s}, LeanBoot.Reachable (table c).start (table c).step s → ∀ name,
      (table c).read s name = (model (room c.words)).read s name := fun h => table_read c (good h)
  have rd' : ∀ {s}, LeanBoot.Reachable (table c).start (table c).step s → ∀ call name,
      (table c).read ((table c).step s call).1 name =
        (model (room c.words)).read ((model (room c.words)).step s call).1 name := fun h call name => by
    rw [rd (.step call h), eq h]
  exact {
    reads_last_write := fun s name value r done => by
      rw [rd' r]; exact k.reads_last_write s name value (table_reach c r) (eq r _ ▸ done)
    reads_append := fun s name value r ne done => by
      rw [rd' r, rd r]; exact k.reads_append s name value (table_reach c r) ne (eq r _ ▸ done)
    others_unchanged := fun s name other value r ne => by
      rw [rd' r, rd' r, rd r]; exact k.others_unchanged s name other value (table_reach c r) ne
    refused_unchanged := fun s call r no => by
      rw [eq r] at no ⊢; exact k.refused_unchanged s call (table_reach c r) no
    within_size := fun s names r hn => by
      have := k.within_size s names (table_reach c r) hn
      simp only [rd r]; exact this
    ends_at_exit := fun s => by
      refine ⟨fun ⟨earlier, h⟩ => ?_, fun name value r => ?_⟩
      · exact (k.ends_at_exit s).1 (h.trans ((start_did _).1.state_eq c.real))
      · rw [eq r, eq r]; exact (k.ends_at_exit s).2 name value (table_reach c r)
    exit_keeps_runtime := fun s name r h => by
      rw [rd' r, rd r, eq r]; exact k.exit_keeps_runtime s name (table_reach c r) h
    read_only_after := fun s call r h => by
      rw [eq r]; exact k.read_only_after s call (table_reach c r) h }

/-- The size that the firmware uses: 12,288 words for variables. All of them take at most 64 KiB, and
one takes at most 32 KiB. -/
def Sizes.firmware : Sizes := ⟨12320, by decide, by unfold Real; decide⟩

end LeanBoot.Core.Variables

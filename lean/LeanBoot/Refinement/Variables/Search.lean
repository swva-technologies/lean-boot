-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Variables.Words

/-!
# Variables: what a search does
-/

namespace LeanBoot.Core.Variables

open LeanBoot.Spec.Variables
open Mem (word put)

variable {n d w : UInt64} {m m' : Mem w}

/-! ## Numbers -/

theorem plus {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem less {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  have := a.toNat_lt; have := b.toNat_lt
  rw [UInt64.toNat_sub]; omega

theorem room_lt (w : UInt64) : room w < 2 ^ 64 := by
  have := w.toNat_lt; unfold room; omega

theorem ofNat_nat {x : Nat} (h : x < 2 ^ 64) : (UInt64.ofNat x).toNat = x := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem load_at {p c : UInt64} (h : p.toNat + c.toNat < room w) :
    load m (p + c) = m.read (32 + (p.toNat + c.toNat)) := by
  have := room_lt w
  have e := plus (a := p) (b := c) (by omega)
  rw [load_eq (by rw [e]; exact h), e]

/-! ## What the words hold -/

/-- The words hold these variables, and there is memory for them. -/
structure In (m : Mem w) (l : List Entry) : Prop where
  /-- Word 2 says how many words they take. -/
  used : (m.read 2).toNat = total l
  /-- They are there. -/
  holds : Holds m 0 (encodeAll l)
  /-- They fit. -/
  fits : total l ≤ room w

theorem In.same {l : List Entry} (h : In m l) (two : m'.read 2 = m.read 2)
    (e : ∀ j, 32 ≤ j → m'.read j = m.read j) : In m' l :=
  ⟨by rw [two, h.used], h.holds.same fun j _ _ => e _ (by omega), h.fits⟩

/-- A variable is at `p`, inside the memory. -/
structure Var (m : Mem w) (p : UInt64) (e : Entry) : Prop where
  /-- Its words. -/
  fields : Fields m p.toNat e
  /-- They are inside. -/
  inside : p.toNat + e.size ≤ room w

theorem In.var {pre post : List Entry} {e : Entry} (h : In m (pre ++ e :: post)) {p : UInt64}
    (hp : p.toNat = total pre) : Var m p e := by
  have b := h.holds
  rw [encodeAll_append, encodeAll_cons, holds_append, holds_append, encodeAll_length,
    Nat.zero_add] at b
  have f := h.fits
  rw [total_append, total_cons] at f
  exact ⟨by rw [hp]; exact holds_encode.mp b.2.1, by omega⟩

variable {p : UInt64} {e : Entry}

/-- The memory has fewer than 2^56 words. No machine has as many. -/
def Real (w : UInt64) : Prop := w.toNat < 2 ^ 56

theorem Var.name_lt (v : Var m p e) (r : Real w) : e.name.length < 2 ^ 59 := by
  have := v.inside; unfold Real at r; unfold Entry.size wordsFor room at this; omega

theorem Var.data_lt (v : Var m p e) (r : Real w) : e.data.length < 2 ^ 59 := by
  have := v.inside; unfold Real at r; unfold Entry.size wordsFor room at this; omega

theorem Var.first (v : Var m p e) : load m p = e.vendor.1 := by
  have := v.inside; have := size_pos e
  rw [load_eq (by omega), v.fields.first]

theorem Var.second (v : Var m p e) : load m (p + 1) = e.vendor.2 := by
  have := v.inside; have := size_pos e
  rw [load_at (by rw [UInt64.toNat_one]; omega), UInt64.toNat_one, v.fields.second]

theorem Var.nameLength (v : Var m p e) : load m (p + 2) = .ofNat e.name.length := by
  have := v.inside; have := size_pos e
  have c : (2 : UInt64).toNat = 2 := rfl
  rw [load_at (by rw [c]; omega), c, v.fields.nameLength]

theorem Var.dataLength (v : Var m p e) : load m (p + 3) = .ofNat e.data.length := by
  have := v.inside; have := size_pos e
  have c : (3 : UInt64).toNat = 3 := rfl
  rw [load_at (by rw [c]; omega), c, v.fields.dataLength]

theorem Var.attributes (v : Var m p e) : load m (p + 4) = e.attributes := by
  have := v.inside; have := size_pos e
  have c : (4 : UInt64).toNat = 4 := rfl
  rw [load_at (by rw [c]; omega), c, v.fields.attributes]

theorem Var.size (v : Var m p e) (r : Real w) : (sizeAt m p).toNat = e.size := by
  have h1 := v.name_lt r; have h2 := v.data_lt r
  have i := v.inside
  have := room_lt w
  have c : (5 : UInt64).toNat = 5 := rfl
  have n1 : (wordsOf (.ofNat e.name.length)).toNat = wordsFor e.name.length := by
    rw [wordsOf_eq (by rw [ofNat_nat (by omega)]; omega), ofNat_nat (by omega)]
  have n2 : (wordsOf (.ofNat e.data.length)).toNat = wordsFor e.data.length := by
    rw [wordsOf_eq (by rw [ofNat_nat (by omega)]; omega), ofNat_nat (by omega)]
  unfold sizeAt
  unfold Entry.size at i ⊢
  rw [v.nameLength, v.dataLength]
  have s1 := plus (a := 5) (b := wordsOf (.ofNat e.name.length)) (by rw [c, n1]; omega)
  rw [plus (by rw [s1, c, n1, n2]; omega), s1, c, n1, n2]

/-- Whether a variable can be seen, as word 3 says. -/
noncomputable def seen (m : Mem w) (e : Entry) : Bool := m.read 3 == 0 || e.runtime

theorem Var.shows (v : Var m p e) : shows m p = seen m e := by
  unfold Variables.shows seen Entry.runtime
  rw [v.attributes, Mem.word_eq]
  congr 1

theorem Var.same (v : Var m p e) (h : ∀ j, 32 ≤ j → m'.read j = m.read j) : Var m' p e := by
  obtain ⟨⟨a, b, c, d, f, g, i⟩, z⟩ := v
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩, z⟩ <;> rw [h _ (by omega)]
  all_goals first | assumption | exact g j hj | exact i j hj

/-- Two variables in the same place are one. -/
theorem Var.unique {e' : Entry} (r : Real w) (v : Var m p e) (v' : Var m p e') : e = e' := by
  have a := v.name_lt r; have a' := v'.name_lt r
  have b := v.data_lt r; have b' := v'.data_lt r
  have hn : e.name.length = e'.name.length := by
    have := v.nameLength.symm.trans v'.nameLength
    rw [← UInt64.toNat_inj, ofNat_nat (by omega), ofNat_nat (by omega)] at this; exact this
  have hd : e.data.length = e'.data.length := by
    have := v.dataLength.symm.trans v'.dataLength
    rw [← UInt64.toNat_inj, ofNat_nat (by omega), ofNat_nat (by omega)] at this; exact this
  have en : e.name = e'.name := packed_eq hn fun j hj => by
    rw [← v.fields.name j hj, ← v'.fields.name j (hn ▸ hj)]
  have ed : e.data = e'.data := packed_eq hd fun j hj => by
    rw [← v.fields.data j hj, ← v'.fields.data j (hd ▸ hj), hn]
  have e1 := v.first.symm.trans v'.first
  have e2 := v.second.symm.trans v'.second
  have e3 := v.attributes.symm.trans v'.attributes
  cases e; cases e'
  simp only [Entry.mk.injEq]
  exact ⟨Prod.ext e1 e2, en, e3, ed⟩

/-! ## Comparing a name -/

/-- What a comparison leaves. -/
structure Compared (m m' : Mem w) (yes : Bool) (rounds : Nat) : Prop where
  /-- Every word but 5 is as it was. -/
  keeps : ∀ j, j ≠ 5 → m'.read j = m.read j
  /-- Word 5 has the answer. -/
  says : m'.read 5 = if yes then 1 else 0
  /-- The rounds are few. -/
  rounds : m'.rounds ≤ m.rounds + rounds

theorem five_eq : (5 : UInt64).toNat = 5 := rfl

/-- The loop of a comparison. `f` gives the words of the name that is wanted. It stands for any
function here, or Lean's kernel would work out its sums. -/
theorem compare_loop (v : Var m p e) {f : UInt64 → UInt64} {name : List UInt8} {most : UInt64}
    (len : e.name.length = name.length) (wn : most.toNat = wordsFor e.name.length)
    (hf : ∀ x : UInt64, x.toNat < wordsFor e.name.length → f x = packed name x.toNat) :
    Compared m (loop most 0 (put m 5 1) fun j m =>
      if f j = load m (p + 5 + j) then .again (j + 1) m else .stop (put m 5 0))
      (decide (e.name = name)) (wordsFor e.name.length) := by
  have lt := room_lt w
  have i := v.inside
  unfold Entry.size at i
  refine loop_rule (P := fun left x m' => x.toNat + left = wordsFor e.name.length ∧
      (∀ j, j ≠ 5 → m'.read j = m.read j) ∧ m'.read 5 = 1 ∧
      m'.rounds + left = m.rounds + wordsFor e.name.length ∧
      ∀ j < x.toNat, packed e.name j = packed name j)
    (Q := fun m' => Compared m m' _ _) ?_ ?_ ?_
  · rintro left x m' ⟨hx, k, one, rs, same⟩
    have x1 : (x + 1).toNat = x.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
    have e1 : f x = packed name x.toNat := hf x (by omega)
    have p5 : (p + 5).toNat = p.toNat + 5 := plus (by rw [five_eq]; omega)
    have e2 : load m'.tick (p + 5 + x) = packed e.name x.toNat := by
      rw [load_at (by rw [p5]; omega), p5, Mem.read_tick, k _ (by omega),
        v.fields.name _ (by omega)]
    rw [e1, e2]
    by_cases q : packed name x.toNat = packed e.name x.toNat
    · rw [ite_eq_left q]
      refine ⟨by omega, k, one, by rw [Mem.rounds_tick]; omega, fun j hj => ?_⟩
      by_cases h : j = x.toNat
      · rw [h, q]
      · exact same j (by omega)
    · rw [ite_eq_right q]
      refine ⟨fun j hj => ?_, ?_, by rw [Mem.rounds_put, Mem.rounds_tick]; omega⟩
      · rw [Mem.read_put]; exact (ite_eq_right hj).trans (k j hj)
      · rw [Mem.read_put]
        have : ¬ e.name = name := fun h => q (by rw [h])
        simp [this]
  · rintro x m' ⟨hx, k, one, rs, same⟩
    have : e.name = name :=
      packed_eq (len) fun j hj => same j (by omega)
    exact ⟨k, by rw [one]; simp [this], by omega⟩
  · rw [wn]
    refine ⟨Nat.zero_add _, fun j hj => ?_, ?_, by rw [Mem.rounds_put], fun j hj => ?_⟩
    · rw [Mem.read_put]; exact ite_eq_right hj
    · rw [Mem.read_put]; exact ite_eq_left rfl
    · exact absurd hj (Nat.not_lt_zero _)

theorem compare_did (r : Real w) (v : Var m p e) (t : Input n) (a b : UInt64) :
    Compared m (compare t a b p m) (e.is (a, b) (bytesOf t) && seen m e) (wordsFor e.name.length) := by
  have lt := room_lt w
  have i := v.inside
  have ln := v.name_lt r
  unfold compare
  rw [v.first, v.second, v.nameLength, v.shows]
  by_cases c : (e.vendor.1 == a && e.vendor.2 == b && UInt64.ofNat e.name.length == n && seen m e) = true
  · rw [ite_eq_left c]
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
    have len : e.name.length = n.toNat := by rw [← c3, ofNat_nat (by omega)]
    have wn : (wordsOf n).toNat = wordsFor e.name.length := by rw [wordsOf_eq (by omega), len]
    have is_ : (e.is (a, b) (bytesOf t) && seen m e) = decide (e.name = bytesOf t) := by
      rw [c4, Bool.and_true, Entry.is, ← c1, ← c2]; simp
    rw [is_]
    exact compare_loop v (f := fun j => eight t (8 * j)) (by rw [len, bytesOf_length]) wn fun x hx =>
      eight_eq t (by unfold wordsFor at hx; omega)
  · rw [ite_eq_right c]
    have no : (e.is (a, b) (bytesOf t) && seen m e) = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [Bool.and_eq_true, Entry.is, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine c ?_
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨by rw [h1], by rw [h1]⟩, ?_⟩, h3⟩
      rw [h2, bytesOf_length]; simp
    rw [no]
    refine ⟨fun j hj => ?_, ?_, by rw [Mem.rounds_put]; exact Nat.le_add_right _ _⟩
    · rw [Mem.read_put]; exact ite_eq_right hj
    · rw [Mem.read_put]; exact ite_eq_left rfl

/-! ## Searching -/

/-- What a search leaves. It looked at the variables `l`, and `front` are those before. -/
structure Searched (m m' : Mem w) (front l : List Entry) (good : Entry → Bool) : Prop where
  /-- Every word but 1, 4 and 5 is as it was. -/
  keeps : ∀ j, j ≠ 1 → j ≠ 4 → j ≠ 5 → m'.read j = m.read j
  /-- The rounds are few. -/
  rounds : m'.rounds ≤ m.rounds + total l + 1
  /-- Nothing was found, or the first good one. -/
  found : (m'.read 4 = 0 ∧ ∀ e ∈ l, good e = false) ∨
    ∃ pre e post, l = pre ++ e :: post ∧ m'.read 4 = 1 ∧
      (m'.read 1).toNat = total front + total pre ∧ good e = true ∧ ∀ x ∈ pre, good x = false

theorem walk {look : UInt64 → Mem w → Mem w} {yes : UInt64 → Mem w → Prop}
    [∀ p m, Decidable (yes p m)] {good : Entry → Bool} {front l : List Entry} (r : Real w)
    (h : In m (front ++ l)) (hp : p.toNat = total front)
    (did : ∀ (m' : Mem w) p e, (∀ j, j ≠ 1 → j ≠ 4 → j ≠ 5 → m'.read j = m.read j) → Var m' p e →
      (∀ j, j ≠ 5 → (look p m').read j = m'.read j) ∧
        (look p m').rounds ≤ m'.rounds + (e.size - 1) ∧ (yes p (look p m') ↔ good e = true)) :
    Searched m (loop (word m 2) p (put m 4 0) fun p m =>
      if p < word m 2 then
        if yes p (look p m) then .stop (put (put (look p m) 4 1) 1 p)
        else .again (p + sizeAt (look p m) p) (look p m)
      else .stop m) front l good := by
  have lt := room_lt w
  have fits := h.fits
  have used := h.used
  rw [total_append] at fits used
  have two : (2 : UInt64).toNat = 2 := rfl
  refine loop_rule (P := fun left x m' => ∃ pre post, l = pre ++ post ∧
      x.toNat = total front + total pre ∧ (∀ e ∈ pre, good e = false) ∧
      (∀ j, j ≠ 1 → j ≠ 4 → j ≠ 5 → m'.read j = m.read j) ∧ m'.read 4 = 0 ∧
      m'.rounds ≤ m.rounds + total pre ∧ pre.length + left = total front + total l)
    (Q := fun m' => Searched m m' front l good) ?_ ?_ ?_
  · rintro left x m' ⟨pre, post, rfl, hx, no, k, z, rs, len⟩
    have c : x < word m'.tick 2 ↔ x.toNat < total front + total (pre ++ post) := by
      rw [UInt64.lt_iff_toNat_lt, Mem.word_eq, Mem.read_tick, two,
        k 2 (by decide) (by decide) (by decide), used]
    cases post with
    | nil =>
      rw [ite_eq_right (by rw [c]; simp; omega)]
      exact ⟨k, by simp only [Mem.rounds_tick, List.append_nil]; omega,
        .inl ⟨z, by simpa using no⟩⟩
    | cons e post =>
      have pos := size_pos e
      rw [total_append, total_cons] at fits
      rw [ite_eq_left (by rw [c, total_append, total_cons]; omega)]
      have inn : In m'.tick ((front ++ pre) ++ e :: post) := by
        rw [List.append_assoc]
        exact h.same (k 2 (by decide) (by decide) (by decide)) fun j _ =>
          k j (by omega) (by omega) (by omega)
      have v := inn.var (p := x) (by rw [total_append, hx])
      obtain ⟨d1, d2, d3⟩ := did m'.tick x e k v
      have v' : Var (look x m'.tick) x e := v.same fun j _ => d1 j (by omega)
      rw [Mem.rounds_tick] at d2
      by_cases g : good e = true
      · rw [ite_eq_left (d3.mpr g)]
        refine ⟨fun j h1 h4 h5 => ?_, ?_, .inr ⟨pre, e, post, rfl, ?_, ?_, g, no⟩⟩
        · rw [Mem.read_put]
          refine (ite_eq_right h1).trans ?_
          rw [Mem.read_put]
          exact (ite_eq_right h4).trans ((d1 j h5).trans (k j h1 h4 h5))
        · simp only [Mem.rounds_put, total_append, total_cons]; omega
        · simp
        · simp [hx]
      · rw [ite_eq_right fun h => g (d3.mp h)]
        have sz := v'.size r
        refine ⟨pre ++ [e], post, by simp, ?_, ?_, fun j h1 h4 h5 => (d1 j h5).trans (k j h1 h4 h5),
          (d1 4 (by decide)).trans z, ?_, ?_⟩
        · rw [plus (by rw [sz]; omega), sz, hx]; simp; omega
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact no x hx
          · cases List.mem_singleton.mp hx; simpa using g
        · simp only [total_append, total_cons, total_nil]; omega
        · simp only [List.length_append, List.length_singleton]; omega
  · rintro x m' ⟨pre, post, rfl, hx, no, k, z, rs, len⟩
    have a := total_length pre
    rw [total_append] at len
    have : post = [] := by
      cases post with
      | nil => rfl
      | cons e post => have := size_pos e; rw [total_cons] at len; omega
    subst this
    exact ⟨k, by simp only [List.append_nil]; omega, .inl ⟨z, by simpa using no⟩⟩
  · refine ⟨[], l, rfl, by rw [hp]; rfl, by simp, fun j _ h4 _ => ?_, ?_,
      by rw [Mem.rounds_put]; exact Nat.le_add_right _ _, ?_⟩
    · rw [Mem.read_put]; exact ite_eq_right h4
    · rw [Mem.read_put]; exact ite_eq_left rfl
    · rw [Mem.word_eq, two, used]; simp

theorem seen_same (k : m'.read 3 = m.read 3) : seen m' = seen m := by
  funext e; unfold seen; rw [k]

theorem seek_did {l : List Entry} (r : Real w) (h : In m l) (t : Input n) (a b : UInt64) :
    Searched m (seek t a b m) [] l fun e => e.is (a, b) (bytesOf t) && seen m e := by
  refine walk (look := compare t a b) (yes := fun _ m => word m 5 = 1) (p := 0) r (by simpa using h)
    rfl fun m' p e k v => ?_
  have c := compare_did r v t a b
  refine ⟨c.keeps, Nat.le_trans c.rounds (by unfold Entry.size; omega), ?_⟩
  rw [Mem.word_eq, five_eq, c.says, seen_same (k 3 (by decide) (by decide) (by decide))]
  split
  next h => simp [h]
  next h => simp [h]

theorem skip_did {front l : List Entry} (r : Real w) (h : In m (front ++ l))
    (hp : p.toNat = total front) : Searched m (skip p m) front l (seen m) := by
  refine walk (look := fun _ m => m) (yes := fun p m => shows m p = true) r h hp fun m' p e k v => ?_
  refine ⟨fun _ _ => rfl, Nat.le_add_right _ _, ?_⟩
  rw [v.shows, seen_same (k 3 (by decide) (by decide) (by decide))]

theorem Searched.in {front l l' : List Entry} {good : Entry → Bool} (s : Searched m m' front l good)
    (h : In m l') : In m' l' :=
  h.same (s.keeps 2 (by decide) (by decide) (by decide)) fun j _ => s.keeps j (by omega) (by omega) (by omega)

end LeanBoot.Core.Variables

-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Mapping.Tables

/-!
# Page mapping: looking at pages

The core's walk finds the undivided entry that holds a page. A check of a range goes from entry
to entry. The number of entries that end after the page it is at falls every time, so it ends
after no more rounds than there are entries.
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping
open Mem (word put)
open Rows

variable {w : UInt64} {m m' : Mem w} {base n : Nat} {l : List (Nat × Nat)}
  {access : Nat → Access}

/-- The page is in the pages of entry `i`, which is undivided. -/
structure Holds (l : List (Nat × Nat)) (p t i : Nat) (r : Nat × Nat) : Prop where
  /-- The table is there. -/
  row : l[t]? = some r
  /-- So is the entry. -/
  lt : i < 512
  /-- It has no table. -/
  alone : Undivided l r i
  /-- The page is not before it. -/
  first : page r i ≤ p
  /-- Nor after it. -/
  last : p < page r i + r.2

theorem Undivided.or (l : List (Nat × Nat)) (r : Nat × Nat) (i : Nat) :
    Undivided l r i ∨ r.2 ≠ 1 ∧ (page r i, r.2 / 512) ∈ l := by
  unfold Undivided
  by_cases h : r.2 = 1
  · exact .inl (.inl h)
  · by_cases h' : (page r i, r.2 / 512) ∈ l
    · exact .inr ⟨h, h'⟩
    · exact .inl (.inr h')

/-- What an entry says to the core: it is a link to a table, or the use of its pages. -/
theorem Tables.reads (t : Tables m base l n access) (pl : 1 < l.length → Placed m base) (s : Shaped l)
    (hn : l.length ≤ n) {u i : Nat} {r : Nat × Nat} (h : l[u]? = some r) (hi : i < 512) :
    (Undivided l r i ∧ cellAt m u i = entry (page r i) r.2 (access (page r i)) ∧
      (r.2 ≠ 1 → cellAt m u i % 4 ≠ 3)) ∨
    ∃ v, r.2 ≠ 1 ∧ l[v]? = some (page r i, r.2 / 512) ∧ v < room w ∧ cellAt m u i = link base v ∧
      cellAt m u i % 4 = 3 ∧ Placed m base := by
  obtain ⟨z0, z1⟩ := s.sizes (get_mem h)
  have pg := (s.page_lt (get_mem h) hi).1
  rcases Undivided.or l r i with un | ⟨ne, mm⟩
  · have e := t.leaves u r h i hi un
    exact .inl ⟨un, e, fun ne => by rw [e]; exact entry_mod (by omega) (by omega) ne⟩
  · obtain ⟨v, hv⟩ := mem_get mm
    have vl := get_lt hv
    have fits := t.fits
    have e := (t.links u r h i hi ne v hv).1 (by omega)
    have more : v ≠ 0 := fun h => by
      rw [h, t.root] at hv
      have := congrArg Prod.snd (Option.some.inj hv)
      dsimp only at this; omega
    have pl := pl (by omega)
    exact .inr ⟨v, ne, hv, by omega, e, by rw [e]; exact link_mod pl.even (pl.fits (by omega)), pl⟩

/-- What a look leaves, if it finds an entry. -/
def Looked (m m' : Mem w) (l : List (Nat × Nat)) (access : Nat → Access) (p : Nat) : Prop :=
  (∀ j, j ≠ 12 → j ≠ 13 → m'.read j = m.read j) ∧ m'.rounds = m.rounds ∧
    m'.read 12 = num (access p) ∧
    ∃ t i r, Holds l p t i r ∧ (m'.read 13).toNat = page r i + r.2

theorem tell_did (s : Shaped l) (ev : Even l access) {t i : Nat} {r : Nat × Nat} {p size : UInt64}
    (h : Holds l p.toNat t i r) (hs : size.toNat = r.2) :
    Looked m (tell m (entry (page r i) r.2 (access (page r i))) p size) l access p.toNat := by
  obtain ⟨z0, z1⟩ := s.sizes (get_mem h.row)
  obtain ⟨pg, al⟩ := s.page_lt (get_mem h.row) h.lt
  have hf := h.first
  have hl := h.last
  unfold tell
  refine ⟨fun j h1 h2 => ?_, rfl, ?_, t, i, r, h, ?_⟩
  · rw [Mem.read_put, Mem.read_put]
    exact (ite_eq_right h2).trans (ite_eq_right h1)
  · rw [Mem.read_put, Mem.read_put]
    refine (ite_eq_right (by decide)).trans ((ite_eq_left rfl).trans ?_)
    rw [accessOf_entry (by omega) (by omega), ev r (get_mem h.row) i h.lt h.alone _ hf hl]
  · rw [Mem.read_put]
    refine (congrArg UInt64.toNat (ite_eq_left rfl)).trans ?_
    have : p.toNat / size.toNat * size.toNat = page r i := by
      rw [hs]
      rcases z1 with ⟨z, -⟩ | ⟨z, -⟩ | ⟨z, -⟩ <;> rw [z] at al hl ⊢ <;> omega
    rw [UInt64.toNat_add, UInt64.toNat_mul, div_nat, Nat.mod_eq_of_lt (a := _ * _) (by omega), this, hs]
    omega

theorem look_did (t : Tables m base l n access) (pl : 1 < l.length → Placed m base) (s : Shaped l)
    (ev : Even l access) (hn : l.length ≤ n) {p : UInt64} (hp : p.toNat < 2 ^ 27) :
    Looked m (look m p) l access p.toNat := by
  have fits := t.fits
  have r0 := get_lt t.root
  have h1 : 0 < slots w := slots_lt.mpr (by simp only [UInt64.toNat_zero]; omega)
  have i1 : (p / 262144 % 512).toNat = p.toNat / 2 ^ 18 % 512 := by
    rw [UInt64.toNat_mod, div_nat]; rfl
  have i2 : (p / 512 % 512).toNat = p.toNat / 512 % 512 := by
    rw [UInt64.toNat_mod, div_nat]; rfl
  have i3 : (p % 512).toNat = p.toNat % 512 := by rw [UInt64.toNat_mod]; rfl
  have target_ : Placed m base → ∀ v < room w, (target m (link base v)).toNat = v := fun pl v hv => by
    unfold target
    rw [Mem.word_eq]
    exact link_target pl.even (pl.fits hv) pl.told
  unfold look
  rw [dite_eq_left h1]
  have c1 := (rootCell_eq (m := m) h1 (remainder (p / 262144))).trans (congrArg _ i1)
  generalize rootCell m (p / 262144 % 512) h1 (remainder _) = x at c1
  subst c1
  dsimp only
  rcases t.reads pl s hn t.root (Nat.mod_lt (p.toNat / 2 ^ 18) (by decide : 0 < 512)) with
    ⟨un, e, ne⟩ | ⟨v, -, hv, vr, e, y, pl⟩
  · rw [ite_eq_right (ne (by decide)), e]
    refine tell_did s ev ⟨t.root, Nat.mod_lt _ (by decide), un, ?_, ?_⟩ rfl <;>
      simp only [page] <;> omega
  rw [ite_eq_left y, e]
  have h2 : target m (link base v) < slots w := slots_lt.mpr (by rw [target_ pl v vr]; exact vr)
  rw [dite_eq_left h2]
  have c2 := cell_eq (m := m) h2 (remainder (p / 512))
  rw [target_ pl v vr, i2] at c2
  generalize cell m (target m (link base v)) (p / 512 % 512) h2 (remainder _) = x at c2
  subst c2
  rcases t.reads (fun _ => pl) s hn hv (Nat.mod_lt (p.toNat / 512) (by decide : 0 < 512)) with
    ⟨un, e, ne⟩ | ⟨u, -, hu, ur, e, y, -⟩
  · rw [ite_eq_right (ne (show 2 ^ 18 / 512 ≠ 1 by decide)), e]
    refine tell_did s ev ⟨hv, Nat.mod_lt _ (by decide), un, ?_, ?_⟩ rfl <;>
      simp only [page] <;> omega
  rw [ite_eq_left y, e]
  have h3 : target m (link base u) < slots w := slots_lt.mpr (by rw [target_ pl u ur]; exact ur)
  rw [dite_eq_left h3]
  rw [cell_eq, target_ pl u ur, i3]
  rcases t.reads (fun _ => pl) s hn hu (Nat.mod_lt p.toNat (by decide : 0 < 512)) with
    ⟨un, e, -⟩ | ⟨-, ne, -⟩
  · rw [e]
    refine tell_did s ev ⟨hu, Nat.mod_lt _ (by decide), un, ?_, ?_⟩
      (show 1 = 2 ^ 18 / 512 / 512 by decide) <;>
      simp only [page] <;> omega
  · exact absurd (show 2 ^ 18 / 512 / 512 = 1 by decide) ne

/-! ## Checking a range -/

/-- How many entries end after a page. The entries of all tables are numbered through. -/
def after (l : List (Nat × Nat)) (p : Nat) : Nat :=
  (List.range (l.length * 512)).countP fun k =>
    match l[k / 512]? with
    | some r => p < page r (k % 512) + r.2
    | none => false

theorem countP_lt {α : Type} {f g : α → Bool} : ∀ {l : List α} {x : α}, (∀ y, g y = true → f y = true) →
    x ∈ l → f x = true → g x = false → l.countP g < l.countP f
  | a :: l, x, le, hx, hf, hg => by
    have mono := List.countP_mono_left (l := l) fun y _ => le y
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hf, hg]; simp only [ite_true, ite_false, Bool.false_eq_true]; omega
    · have := countP_lt le hx hf hg
      cases h : g a
      · simp only [ite_false, Bool.false_eq_true]; omega
      · rw [le a h]; omega

theorem after_lt {p t i : Nat} {r : Nat × Nat} (h : Holds l p t i r) :
    after l (page r i + r.2) < after l p := by
  have := h.last
  have lt := get_lt h.row
  have hi := h.lt
  have e1 : (t * 512 + i) / 512 = t := by omega
  have e2 : (t * 512 + i) % 512 = i := by omega
  refine countP_lt (x := t * 512 + i) (fun k => ?_) (List.mem_range.mpr (by omega)) ?_ ?_
  · cases l[k / 512]? with
    | none => exact id
    | some r => simp only [decide_eq_true_eq]; omega
  · rw [e1, e2, h.row]; exact decide_eq_true this
  · rw [e1, e2, h.row]; exact decide_eq_false (Nat.lt_irrefl _)

theorem after_le (p : Nat) : after l p ≤ l.length * 512 := by
  have := List.countP_le_length (l := List.range (l.length * 512)) (p := fun k =>
    match l[k / 512]? with
    | some r => decide (p < page r (k % 512) + r.2)
    | none => false)
  rwa [List.length_range] at this

theorem every_did (t : Tables m base l n access) (pl : 1 < l.length → Placed m base) (s : Shaped l)
    (ev : Even l access) (hn : l.length ≤ n) {first last : UInt64} (hl : last.toNat ≤ 2 ^ 27)
    (need : Need) :
    (∀ j, j ≠ 12 → j ≠ 13 → j ≠ 14 → (Core.Mapping.every m first last (needNum need)).read j = m.read j) ∧
    (Core.Mapping.every m first last (needNum need)).rounds ≤ m.rounds + 126977 ∧
    ((Core.Mapping.every m first last (needNum need)).read 14 = 0 ↔
      Spec.Mapping.every first.toNat last.toNat (fun p => (access p).meets need) = false) := by
  have rl := room_le w
  have fits := t.fits
  have cnt := t.count
  have goal : ∀ m' : Mem w, ((m'.read 14 = 0 ∧
      ∃ p, first.toNat ≤ p ∧ p < last.toNat ∧ (access p).meets need = false) ∨
      m'.read 14 = 1 ∧ ∀ p, first.toNat ≤ p → p < last.toNat → (access p).meets need = true) →
      (m'.read 14 = 0 ↔
        Spec.Mapping.every first.toNat last.toNat (fun p => (access p).meets need) = false) := by
    intro m' h
    unfold Spec.Mapping.every
    rw [List.all_eq_false]
    simp only [List.mem_range'_1]
    rcases h with ⟨z, p, h1, h2, h3⟩ | ⟨z, h⟩
    · exact ⟨fun _ => ⟨p, by omega, by rw [h3]; decide⟩, fun _ => z⟩
    · refine ⟨fun e => absurd (z.symm.trans e) (by decide), fun ⟨p, h1, h2⟩ => ?_⟩
      exact absurd (h p (by omega) (by omega)) h2
  have most : (word m 2 * 512 + 1).toNat = l.length * 512 + 1 := by
    rw [Mem.word_eq]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      cnt]
    omega
  unfold Core.Mapping.every
  refine loop_rule (P := fun left p m' => after l p.toNat < left ∧
      m'.rounds + left ≤ m.rounds + 126977 ∧
      (∀ j, j ≠ 12 → j ≠ 13 → j ≠ 14 → m'.read j = m.read j) ∧ m'.read 14 = 0 ∧
      first.toNat ≤ p.toNat ∧
      ∀ q, first.toNat ≤ q → q < p.toNat → q < last.toNat → (access q).meets need = true)
    (Q := fun m' => (∀ j, j ≠ 12 → j ≠ 13 → j ≠ 14 → m'.read j = m.read j) ∧
      m'.rounds ≤ m.rounds + 126977 ∧ (m'.read 14 = 0 ↔
        Spec.Mapping.every first.toNat last.toNat (fun p => (access p).meets need) = false)) ?_ ?_ ?_
  · rintro left p m' ⟨a, r, k, z, le, ok⟩
    dsimp only
    by_cases c : p < last
    · rw [ite_eq_left c]
      have c' := UInt64.lt_iff_toNat_lt.mp c
      obtain ⟨k', r', e, u, i, row, h, e'⟩ := look_did (m := m'.tick) (p := p)
        (t.same (m' := m'.tick) fun j h => k j (by omega) (by omega) (by omega))
        (fun h => (pl h).keep (m' := m'.tick) fun j o => k j (by unfold Other at o; omega)
          (by unfold Other at o; omega) (by unfold Other at o; omega)) s ev hn (by omega)
      rw [Mem.word_eq, show (look m'.tick p).read (UInt64.toNat 12) = _ from e, suits_eq]
      have k2 : ∀ j, j ≠ 12 → j ≠ 13 → j ≠ 14 → (look m'.tick p).read j = m.read j :=
        fun j h1 h2 h3 => (k' j h1 h2).trans (k j h1 h2 h3)
      have z2 : (look m'.tick p).read 14 = 0 := (k' 14 (by decide) (by decide)).trans z
      cases y : (access p.toNat).meets need with
      | true =>
        rw [ite_eq_left rfl]
        have := after_lt h
        have hf := h.first
        have hl := h.last
        have e2 : (word (look m'.tick p) 13).toNat = page row i + row.2 := by
          rw [Mem.word_eq]; exact e'
        refine ⟨by rw [e2]; omega, by rw [r']; simp only [Mem.rounds_tick]; omega, k2, z2, by omega,
          fun q h1 h2 h3 => ?_⟩
        rw [e2] at h2
        by_cases q' : q < p.toNat
        · exact ok q h1 q' h3
        · have ee := ev row (get_mem h.row) i h.lt h.alone
          rw [ee q (by omega) h2, ← ee p.toNat hf hl, y]
      | false =>
        rw [ite_eq_right (by decide)]
        exact ⟨k2, by rw [r']; simp only [Mem.rounds_tick]; omega,
          goal _ (.inl ⟨z2, p.toNat, le, c', y⟩)⟩
    · rw [ite_eq_right c]
      rw [UInt64.lt_iff_toNat_lt] at c
      refine ⟨fun j h1 h2 h3 => ?_, by simp only [Mem.rounds_put, Mem.rounds_tick]; omega,
        goal _ (.inr ⟨?_, fun q h1 h2 => ok q h1 (by omega) h2⟩)⟩
      · rw [Mem.read_put]; exact (ite_eq_right h3).trans (k j h1 h2 h3)
      · rw [Mem.read_put]; exact ite_eq_left rfl
  · rintro p m' ⟨a, -⟩
    exact absurd a (Nat.not_lt_zero _)
  · have := after_le (l := l) first.toNat
    refine ⟨by omega, by rw [Mem.rounds_put]; omega, fun j h1 h2 h3 => ?_, ?_, Nat.le_refl _,
      fun q h1 h2 => absurd h1 (by omega)⟩
    · rw [Mem.read_put]; exact ite_eq_right h3
    · rw [Mem.read_put]; exact ite_eq_left rfl

end LeanBoot.Core.Mapping

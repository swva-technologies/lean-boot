-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Mapping.Tables

/-!
# Page mapping: several tables, and changes of a range

What `cut` and `fill` do to the tables, one after the other, and what `change` answers.
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping
open Mem (word put)
open Rows

variable {w : UInt64} {m m' : Mem w} {base n : Nat} {l regions : List (Nat × Nat)}
  {access : Nat → Access}

/-! ## Cutting -/

theorem give_not (z : m.read 0 ≠ 0) (first size : UInt64) : give m first size = m := by
  unfold give
  rw [Mem.word_eq, nat0, ite_eq_right z]

theorem cut_not (z : m.read 0 ≠ 0) (edge : UInt64) : cut m edge = m := by
  unfold cut
  split
  · rfl
  · dsimp only; rw [give_not z, give_not z, ite_self]

theorem Given.trans {x : List (Nat × Nat) × Bool} {y : List (Nat × Nat) × Bool} {a b : Nat}
    {m'' : Mem w} (g : Given m m' base n l access x a)
    (h : Given m' m'' base n (whole x.1) access y b) : Given m m'' base n l access y (a + b) :=
  ⟨h.tables, Nat.le_trans g.more h.more, h.status, g.kept.trans h.kept,
    fun t ht i hi => (h.cells t (Nat.lt_of_lt_of_le ht g.more) i hi).trans (g.cells t ht i hi),
    by have := g.rounds; have := h.rounds; omega⟩

theorem Given.most {x : List (Nat × Nat) × Bool} {a b : Nat} (g : Given m m' base n l access x a)
    (h : a ≤ b) : Given m m' base n l access x b :=
  ⟨g.tables, g.more, g.status, g.kept, g.cells, Nat.le_trans g.rounds (by omega)⟩

theorem Given.none (t : Tables m base (whole regions) n access) (z : m.read 0 = 0) :
    Given m m base n (whole regions) access (regions, true) 0 :=
  ⟨t, Nat.le_refl _, z, fun _ _ => rfl, fun _ _ _ _ => rfl, Nat.le_refl _⟩

theorem edge_mod {edge : UInt64} : (edge % 262144 = 0 ↔ edge.toNat % 2 ^ 18 = 0) ∧
    (edge % 512 = 0 ↔ edge.toNat % 512 = 0) ∧
    (edge / 262144 * 262144).toNat = edge.toNat / 2 ^ 18 * 2 ^ 18 ∧
    (edge / 512 * 512).toNat = edge.toNat / 512 * 512 := by
  have := edge.toNat_lt
  simp only [← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_mul, UInt64.toNat_div,
    UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, true_and]
  omega

theorem cut_did (t : Tables m base (whole regions) n access) (p : Placed m base)
    (s : Shaped (whole regions)) (ev : Even (whole regions) access)
    (hn : n ≤ (whole regions).length) (z : m.read 0 = 0) {edge : UInt64}
    (he : edge.toNat ≤ 2 ^ 27) :
    Given m (cut m edge) base n (whole regions) access
      (Spec.Mapping.cut (room w) regions edge.toNat) 2016 := by
  obtain ⟨e1, e2, e3, e4⟩ := edge_mod (edge := edge)
  unfold cut Spec.Mapping.cut
  dsimp only
  by_cases c : edge.toNat % 2 ^ 18 = 0
  · rw [ite_eq_left (e1.mpr c), ite_eq_left c]; exact (Given.none t z).most (by decide)
  rw [ite_eq_right (mt e1.mp c), ite_eq_right c]
  have f := fit_large (l := whole regions) he c
  have g : Given m (give m (edge / 262144 * 262144) 512) base n (whole regions) access
      (Spec.Mapping.give (room w) regions (edge.toNat / 2 ^ 18 * 2 ^ 18, 512)) 1008 := by
    have g := give_did (first := edge / 262144 * 262144) (size := 512) t p s ev hn z
      (by rw [e3]; exact f)
    rw [e3] at g; exact g
  obtain ⟨gv, gm⟩ := give_gave (room := room w) s ev f
  by_cases c' : edge.toNat % 512 = 0
  · rw [ite_eq_left (e2.mpr c'), ite_eq_left c']; exact g.most (by decide)
  rw [ite_eq_right (mt e2.mp c'), ite_eq_right c']
  have st := g.status
  by_cases y : (Spec.Mapping.give (room w) regions (edge.toNat / 2 ^ 18 * 2 ^ 18, 512)).2 = true
  · rw [ite_eq_left y]
    have f' := fit_small he c' (gm y)
    have q := g.trans (give_did g.tables (p.keep g.kept) gv.shaped gv.even
      (Nat.le_trans hn g.more) (st.trans (ite_eq_left y)) (first := edge / 512 * 512) (size := 1)
      (by rw [e4]; exact f'))
    rw [e4] at q; exact q
  · rw [ite_eq_right y, give_not (by rw [st]; rw [ite_eq_right y]; decide)]
    have y' : (Spec.Mapping.give (room w) regions (edge.toNat / 2 ^ 18 * 2 ^ 18, 512)).2 = false := by
      simpa using y
    refine ⟨g.tables, g.more, ?_, g.kept, g.cells, Nat.le_trans g.rounds (by omega)⟩
    rw [st, ite_eq_right y]; rfl

theorem cuts_not {edges : List UInt64} (z : m.read 0 ≠ 0) : edges.foldl cut m = m := by
  induction edges with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, cut_not z, ih]

theorem cuts_did {edges : List UInt64} : ∀ {m : Mem w} {regions},
    Tables m base (whole regions) n access → Placed m base → Shaped (whole regions) →
    Even (whole regions) access → n ≤ (whole regions).length → m.read 0 = 0 →
    (∀ e ∈ edges, e.toNat ≤ 2 ^ 27) →
    Given m (edges.foldl cut m) base n (whole regions) access
      (cuts (room w) regions (edges.map UInt64.toNat)) (2016 * edges.length) := by
  induction edges with
  | nil => exact fun t _ _ _ _ z _ => Given.none t z
  | cons e es ih =>
    intro m regions t p s ev hn z he
    have g := cut_did t p s ev hn z (he e (by simp))
    obtain ⟨gv, -⟩ := cut_gave (room := room w) s ev (he e (by simp))
    rw [List.foldl_cons, List.map_cons]
    unfold cuts
    dsimp only
    by_cases y : (Spec.Mapping.cut (room w) regions e.toNat).2 = true
    · rw [ite_eq_left y]
      exact (g.trans (ih g.tables (p.keep g.kept) gv.shaped gv.even (Nat.le_trans hn g.more)
        (g.status.trans (ite_eq_left y)) fun e h => he e (by simp [h]))).most
          (by rw [List.length_cons]; omega)
    · rw [ite_eq_right y, cuts_not (by rw [g.status, ite_eq_right y]; decide)]
      exact ⟨g.tables, g.more, by rw [g.status, ite_eq_right y]; rfl, g.kept, g.cells,
        Nat.le_trans g.rounds (by rw [List.length_cons]; omega)⟩

/-! ## Filling -/

/-- What filling leaves. -/
structure Filled (m m' : Mem w) (base n : Nat) (l : List (Nat × Nat)) (access : Nat → Access)
    (first last : Nat) (a : Access) : Prop where
  /-- The tables say what the pages are used for now. -/
  tables : Tables m' base l n fun p => if first ≤ p ∧ p < last then a else access p
  /-- No word before the tables changed. -/
  low : ∀ j < 1536, m'.read j = m.read j
  /-- An entry is as it was, or it was no link and all its pages are in the range. -/
  cells : ∀ t r, l[t]? = some r → ∀ i < 512, cellAt m' t i = cellAt m t i ∨
    (first ≤ page r i ∧ page r i + r.2 ≤ last ∧ (r.2 = 1 ∨ cellAt m t i % 4 ≠ 3) ∧
      cellAt m' t i = entry (page r i) r.2 a)
  /-- How many rounds it took. -/
  rounds : m'.rounds ≤ m.rounds + 127224

theorem fill_tables (t : Tables m base l n access) (p : Placed m base) (s : Shaped l)
    {first last : UInt64} (a : Access) (hl : last.toNat ≤ 2 ^ 27) (c : Cut l first.toNat)
    (c' : Cut l last.toNat) :
    Filled m (fill m first last (num a)) base n l access first.toNat last.toNat a := by
  have rl := room_le w
  have fits := t.fits
  have cnt := t.count
  have row_ : ∀ u < l.length, ∃ r, l[u]? = some r ∧ rowOf m u = r := fun u hu =>
    ⟨_, List.getElem?_eq_getElem hu, t.rows u _ (List.getElem?_eq_getElem hu)⟩
  obtain ⟨low, cells, rounds⟩ := fill_did (m := m) (by omega) (first := first) (last := last)
    (num a) (fun u hu => by
      obtain ⟨r, h, e⟩ := row_ u (by omega)
      rw [e]; exact t.shaped_row s h) hl
  have cell_ : ∀ u r, l[u]? = some r → ∀ i < 512,
      Hit first.toNat last.toNat (page r i) r.2 (cellAt m u i) ∧
        cellAt (fill m first last (num a)) u i = entry (page r i) r.2 a ∨
      ¬ Hit first.toNat last.toNat (page r i) r.2 (cellAt m u i) ∧
        cellAt (fill m first last (num a)) u i = cellAt m u i := fun u r h i hi => by
    rw [cells u i hi, ite_eq_left (by have := get_lt h; omega), t.rows u r h]
    exact hitCell_nat
  refine ⟨?_, low, fun u r h i hi => ?_, by omega⟩
  · exact {
      count := by rw [low 2 (by decide)]; exact cnt
      fits := fits
      root := t.root
      rows := fun u r h => by
        have := get_lt h
        rw [← t.rows u r h]; unfold rowOf; rw [low _ (by omega), low _ (by omega)]
      leaves := fun u r h i hi un => by
        have old := t.leaves u r h i hi un
        obtain ⟨z0, z1⟩ := s.sizes (get_mem h)
        have pl := (s.page_lt (get_mem h) hi).1
        have b := s.beside c (get_mem h) un
        have b' := s.beside c' (get_mem h) un
        rcases cell_ u r h i hi with ⟨y, e⟩ | ⟨y, e⟩
        · rw [e, ite_eq_left ⟨y.1, by have := y.2.1; omega⟩]
        · rw [e, old, ite_eq_right fun q => y ⟨q.1, by omega, ?_⟩]
          by_cases o : r.2 = 1
          · exact .inl o
          · rw [old]; exact .inr (entry_mod (by omega) (by omega) o)
      links := fun u r h i hi ne v hv => by
        have vl := get_lt hv
        have lk := t.links u r h i hi ne v hv
        refine ⟨fun g => ?_, fun g => ?_⟩
        · rcases cell_ u r h i hi with ⟨y, e⟩ | ⟨-, e⟩
          · refine absurd (link_mod p.even (p.fits (by omega : v < room w))) ?_
            rw [← lk.1 g]; exact y.2.2.resolve_left ne
          · rw [e]; exact lk.1 g
        · rw [low _ (by omega), low _ (by omega)]; exact lk.2 g }
  · rcases cell_ u r h i hi with ⟨y, e⟩ | ⟨-, e⟩
    · exact .inr ⟨y.1, y.2.1, y.2.2, e⟩
    · exact .inl e

end LeanBoot.Core.Mapping

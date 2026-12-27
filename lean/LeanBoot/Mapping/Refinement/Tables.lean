-- SPDX-License-Identifier: MIT
import LeanBoot.Mapping.Refinement.Fill
import LeanBoot.Mapping.Refinement.Regions
import LeanBoot.Mapping.Refinement.Words

/-!
# Page mapping: the words that hold the tables

`Tables m base l n access` says that the words hold a table for each region of `l`, that the first
`n` of them are linked, and that each undivided entry says what `access` does of its pages. A
table that is not linked yet has a row that says where its link belongs, and what that entry
holds until then does not matter.
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping
open Mem (word put)
open Rows

variable {w : UInt64} {m m' : Mem w} {base n : Nat} {l : List (Nat × Nat)}
  {access : Nat → Access}

/-- The tables are where the processor can find them. -/
structure Placed (m : Mem w) (base : Nat) : Prop where
  /-- Word 1 says where. -/
  told : (m.read 1).toNat = base
  /-- At the start of a page. -/
  even : base % 4096 = 0
  /-- In the first half of all addresses. -/
  low : base ≤ 2 ^ 38

theorem Placed.fits (h : Placed m base) {t : Nat} (ht : t < room w) :
    base + (t + 4) * 4096 ≤ 2 ^ 39 := by
  have := room_le w
  have := h.low
  omega

/-- What the words hold. -/
structure Tables (m : Mem w) (base : Nat) (l : List (Nat × Nat)) (n : Nat)
    (access : Nat → Access) : Prop where
  /-- There are as many tables as word 2 says. -/
  count : (m.read 2).toNat = l.length
  /-- They fit. -/
  fits : l.length ≤ room w
  /-- The first covers everything. -/
  root : l[0]? = some (0, 2 ^ 18)
  /-- Each has its row. -/
  rows : ∀ t r, l[t]? = some r → rowOf m t = r
  /-- An undivided entry maps its pages. -/
  leaves : ∀ t r, l[t]? = some r → ∀ i < 512, Undivided l r i →
    cellAt m t i = entry (page r i) r.2 (access (page r i))
  /-- Any other is a link, or will be. -/
  links : ∀ t r, l[t]? = some r → ∀ i < 512, r.2 ≠ 1 → ∀ u, l[u]? = some (page r i, r.2 / 512) →
    (u < n → cellAt m t i = link base u) ∧
    (n ≤ u → (m.read (32 + 4 * u + 2)).toNat = 1536 + 512 * t + i ∧
      m.read (32 + 4 * u + 3) = link base u)

/-- The words that say nothing of tables: the address, the stage, the firmware and the RAM. -/
def Other (j : Nat) : Prop := j = 1 ∨ 3 ≤ j ∧ j < 12 ∨ 1024 ≤ j ∧ j < 1536

/-- They are as they were. -/
def Kept (m m' : Mem w) : Prop := ∀ j, Other j → m'.read j = m.read j

theorem Kept.trans {m'' : Mem w} (h : Kept m m') (h' : Kept m' m'') : Kept m m'' :=
  fun j o => (h' j o).trans (h j o)

theorem Placed.keep (p : Placed m base) (k : Kept m m') : Placed m' base :=
  ⟨by rw [k 1 (.inl rfl)]; exact p.told, p.even, p.low⟩

theorem get_mem {t : Nat} {r : Nat × Nat} (h : l[t]? = some r) : r ∈ l := List.mem_of_getElem? h

theorem get_lt {t : Nat} {r : Nat × Nat} (h : l[t]? = some r) : t < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem mem_get {r : Nat × Nat} (h : r ∈ l) : ∃ t : Nat, l[t]? = some r := List.mem_iff_getElem?.mp h

theorem get_once (s : Shaped l) {t u : Nat} {r : Nat × Nat} (h : l[t]? = some r)
    (h' : l[u]? = some r) : t = u := by
  exact (List.Nodup.getElem?_inj (get_lt h) s.once).mp (h.trans h'.symm)

/-- Words that hold tables still do if only words of the core's own changed. -/
theorem Tables.same (t : Tables m base l n access) (h : ∀ j, j = 2 ∨ 32 ≤ j → m'.read j = m.read j) :
    Tables m' base l n access where
  count := by rw [h 2 (.inl rfl)]; exact t.count
  fits := t.fits
  root := t.root
  rows u r hu := by
    rw [← t.rows u r hu]; unfold rowOf; rw [h _ (by omega), h _ (by omega)]
  leaves u r hu i hi d := by
    rw [← t.leaves u r hu i hi d]; exact h _ (by omega)
  links u r hu i hi d v hv := by
    unfold cellAt; rw [h _ (by omega), h _ (by omega), h _ (by omega)]
    exact t.links u r hu i hi d v hv

theorem Tables.shaped_row (_ : Tables m base l n access) (s : Shaped l) {t : Nat} {r : Nat × Nat}
    (h : l[t]? = some r) : Row r := by
  obtain ⟨a, b⟩ := s.sizes (get_mem h)
  exact ⟨a, by omega⟩

/-- A search finds the place of a region among the tables. -/
theorem Tables.seek (t : Tables m base l n access) {first size : UInt64} :
    (∀ j, j ≠ 14 → (seek m first size).read j = m.read j) ∧
    (seek m first size).rounds ≤ m.rounds + l.length ∧
    ((seek m first size).read 14 = 0 ∧ (first.toNat, size.toNat) ∉ l ∨
      ∃ u, l[u]? = some (first.toNat, size.toNat) ∧
        ((seek m first size).read 14).toNat = u + 1) := by
  have d := seek_did (m := m) (by rw [t.count]; exact t.fits) first size
  have c := t.count
  refine ⟨d.keeps, c ▸ d.rounds, ?_⟩
  rcases d.found with ⟨z, no⟩ | ⟨u, hu, z, e⟩
  · refine .inl ⟨z, fun h => ?_⟩
    obtain ⟨u, hu⟩ := mem_get h
    exact no u (by have := get_lt hu; omega) (t.rows u _ hu)
  · refine .inr ⟨u, ?_, z⟩
    have lt : u < l.length := by omega
    rw [List.getElem?_eq_getElem lt, ← e, t.rows u _ (List.getElem?_eq_getElem lt)]

/-! ## A new table -/

/-- What giving tables leaves. -/
structure Given (m m' : Mem w) (base n : Nat) (l : List (Nat × Nat)) (access : Nat → Access)
    (x : List (Nat × Nat) × Bool) (most : Nat) : Prop where
  /-- The new tables. -/
  tables : Tables m' base (whole x.1) n access
  /-- None went. -/
  more : l.length ≤ (whole x.1).length
  /-- The answer. -/
  status : m'.read 0 = if x.2 then 0 else 3
  /-- Words that say something else are as they were. -/
  kept : Kept m m'
  /-- So are the entries of the old tables. -/
  cells : ∀ t < l.length, ∀ i < 512, cellAt m' t i = cellAt m t i
  /-- How many rounds it took. -/
  rounds : m'.rounds ≤ m.rounds + most

variable {regions : List (Nat × Nat)}

theorem nat0 : UInt64.toNat 0 = 0 := rfl

theorem nat1 : UInt64.toNat 1 = 1 := rfl

theorem nat2 : UInt64.toNat 2 = 2 := rfl

theorem nat14 : UInt64.toNat 14 = 14 := rfl

theorem div_nat {a b : UInt64} : (a / b).toNat = a.toNat / b.toNat := UInt64.toNat_div ..

theorem give_did (t : Tables m base (whole regions) n access) (p : Placed m base)
    (s : Shaped (whole regions)) (ev : Even (whole regions) access)
    (hn : n ≤ (whole regions).length) (z : m.read 0 = 0) {first size : UInt64}
    (f : Fit (whole regions) (first.toNat, size.toNat)) :
    Given m (give m first size) base n (whole regions) access
      (Spec.Mapping.give (room w) regions (first.toNat, size.toNat)) 1008 := by
  have rl := room_le w
  have lr := t.fits
  have ll : (whole regions).length = regions.length + 1 := rfl
  obtain ⟨k, r, found⟩ := t.seek (first := first) (size := size)
  have t1 := t.same (m' := seek m first size) fun j h => k j (by omega)
  have sz : size.toNat = 512 ∨ size.toNat = 1 := f.2.imp (·.1) (·.1)
  have k1 : Kept m (seek m first size) := fun j o => k j (by unfold Other at o; omega)
  have z1 : (seek m first size).read 0 = 0 := (k 0 (by decide)).trans z
  unfold give
  simp only [Mem.word_eq, nat0, nat1, nat2, nat14]
  rw [ite_eq_left z]
  change Given m (if (seek m first size).read 14 = 0 then _ else _) _ _ _ _ _ _
  rcases found with ⟨z14, new⟩ | ⟨u, hu, z14⟩
  case inr =>
    have old : (first.toNat, size.toNat) ∈ regions :=
      (mem_whole f.size).mp (get_mem hu)
    rw [ite_eq_right (fun e => by rw [e] at z14; simp at z14)]
    unfold Spec.Mapping.give
    rw [ite_eq_left old]
    exact ⟨t1, Nat.le_refl _, z1, k1, fun a ha i hi => k _ (by omega), by omega⟩
  have new' : (first.toNat, size.toNat) ∉ regions := mt (mem_whole f.size).mpr new
  rw [ite_eq_left z14]
  have n2 : ((seek m first size).read 2).toNat = (whole regions).length := t1.count
  unfold Spec.Mapping.give
  rw [ite_eq_right new']
  change Given m (if hn : (seek m first size).read 2 < slots w then _ else _) _ _ _ _ _ _
  by_cases c : (seek m first size).read 2 < slots w
  case neg =>
    rw [dite_eq_right c, ite_eq_right (by rw [slots_lt] at c; omega)]
    refine ⟨t1.same fun j h => ?_, Nat.le_refl _, by rw [Mem.read_put]; rfl, k1.trans fun j o => ?_,
      fun a ha i hi => ?_, by rw [Mem.rounds_put]; omega⟩
    · rw [Mem.read_put]; exact ite_eq_right (by simp only [UInt64.toNat_zero]; omega)
    · rw [Mem.read_put]; exact ite_eq_right (by unfold Other at o; simp only [UInt64.toNat_zero]; omega)
    · unfold cellAt; rw [Mem.read_put, ite_eq_right (by simp only [UInt64.toNat_zero]; omega)]
      exact k _ (by omega)
  have c' := slots_lt.mp c
  rw [dite_eq_left c, ite_eq_left (by omega)]
  -- The table above.
  generalize hs : seek m first size = m1 at *
  obtain ⟨a, ha, a', il, pg, asz⟩ := f.above (by simp [whole])
  dsimp only at a' il pg asz
  have fl := first.toNat_lt
  have e512 : (size * 512).toNat = size.toNat * 512 := by
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have e3 : (size * 512 * 512).toNat = size.toNat * 512 * 512 := by
    rw [UInt64.toNat_mul, e512]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have ef : (first / (size * 512 * 512) * (size * 512 * 512)).toNat = a.1 := by
    rw [UInt64.toNat_mul, div_nat, e3, a']
    have := Nat.div_mul_le_self first.toNat (size.toNat * 512 * 512)
    exact Nat.mod_eq_of_lt (by omega)
  have ea : ((first / (size * 512 * 512) * (size * 512 * 512)).toNat, (size * 512).toNat) = a := by
    rw [ef, e512]; exact Prod.ext rfl (congrArg Prod.snd a').symm
  obtain ⟨k', r', found'⟩ := t1.seek (first := first / (size * 512 * 512) * (size * 512 * 512))
    (size := size * 512)
  rw [ea] at found'
  generalize hs' : seek m1 (first / (size * 512 * 512) * (size * 512 * 512)) (size * 512) = m2 at *
  have t2 := t1.same (m' := m2) fun j h => k' j (by omega)
  obtain ⟨u, hu, z14'⟩ : ∃ u, (whole regions)[u]? = some a ∧ (m2.read 14).toNat = u + 1 :=
    found'.resolve_left fun h => h.2 ha
  have ul := get_lt hu
  have eu : (m2.read 14 - 1).toNat = u := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [z14']; simp))]
    simp only [UInt64.toNat_one]; omega
  have cu : m2.read 14 - 1 < slots w := slots_lt.mpr (by omega)
  change Given m (if ht : m2.read 14 - 1 < slots w then _ else _) _ _ _ _ _ _
  rw [dite_eq_left cu]
  have ei : (first / (size * 512) % 512).toNat = first.toNat / (size.toNat * 512) % 512 := by
    rw [UInt64.toNat_mod, div_nat, e512]; rfl
  -- What the new table is filled with.
  have fc : accessOf (cell m2 (m2.read 14 - 1) (first / (size * 512) % 512) cu (remainder _)) =
      num (access first.toNat) := by
    rw [cell_eq, eu, ei, t2.leaves u a hu _ il (.inr (by rw [pg, asz]; exact new)), pg]
    exact accessOf_entry f.1 (by have := congrArg Prod.snd a'; dsimp only at this; omega)
  rw [fc]
  obtain ⟨d, d'⟩ := lay_did (m := m2) c' first size (num (access first.toNat))
  have nn : (m1.read 2).toNat = (whole regions).length := n2
  rw [nn] at d
  generalize lay m2 (m1.read 2) first size (num (access first.toNat)) = m3 at *
  -- The words in the end.
  generalize hm : Mem.put (Rows.write m3 (m1.read 2) first size
    (1536 + (m2.read 14 - 1) * 512 + first / (size * 512) % 512)
    (m3.read 1 + (m1.read 2 + 3) * 4096 + 3) (row_inside c)) 2 (m1.read 2 + 1) = m4
  have n1 : (m1.read 2 + 1).toNat = (whole regions).length + 1 := by
    rw [← nn]; exact succ_nat (n := 248) (by omega) (by decide)
  have rd : ∀ j, m4.read j =
      if j = 2 then m1.read 2 + 1
      else if j = 32 + 4 * (whole regions).length then first
      else if j = 32 + 4 * (whole regions).length + 1 then size
      else if j = 32 + 4 * (whole regions).length + 2 then
        1536 + (m2.read 14 - 1) * 512 + first / (size * 512) % 512
      else if j = 32 + 4 * (whole regions).length + 3 then m3.read 1 + (m1.read 2 + 3) * 4096 + 3
      else m3.read j := fun j => by
    rw [← hm, Mem.read_put, write_read, nn]; rfl
  have old : ∀ j, j ≠ 14 → j ≠ 2 → j < 32 + 4 * (whole regions).length ∨
      32 + 4 * (whole regions).length + 4 ≤ j ∧ j < 1536 + 512 * (whole regions).length →
      m4.read j = m.read j := fun j h1 h2 h3 => by
    rw [rd, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      d, ite_eq_right (by omega), k' j h1, k j h1]
  have link_ : m3.read 1 + (m1.read 2 + 3) * 4096 + 3 = link base (whole regions).length := by
    have b1 : (m3.read 1).toNat = base := by rw [d 1, ite_eq_right (by omega), k' 1 (by decide), k 1 (by decide)]; exact p.told
    have := p.low
    rw [← UInt64.toNat_inj, link_nat p.even (p.fits (by omega))]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, b1, nn]
    omega
  have place_ : (1536 + (m2.read 14 - 1) * 512 + first / (size * 512) % 512).toNat =
      1536 + 512 * u + first.toNat / (size.toNat * 512) % 512 := by
    rw [cell_nat cu (remainder _), eu, ei]
  have row_ : ∀ v < (whole regions).length, rowOf m4 v = rowOf m v := fun v hv => by
    unfold rowOf; rw [old _ (by omega) (by omega) (by omega), old _ (by omega) (by omega) (by omega)]
  have cell_ : ∀ v < (whole regions).length, ∀ i < 512, cellAt m4 v i = cellAt m v i :=
    fun v hv i hi => old _ (by omega) (by omega) (by omega)
  have last : ∀ {v : Nat} {r : Nat × Nat},
      (whole regions ++ [(first.toNat, size.toNat)])[v]? = some r →
      v < (whole regions).length ∧ (whole regions)[v]? = some r ∨
        v = (whole regions).length ∧ r = (first.toNat, size.toNat) := fun {v r} h => by
    have lt := get_lt h
    rw [List.length_append, List.length_singleton] at lt
    by_cases q : v < (whole regions).length
    · rw [List.getElem?_append_left q] at h; exact .inl ⟨q, h⟩
    · have : v = (whole regions).length := by omega
      subst this
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h
      exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  refine ⟨?_, ?_, ?_, fun j o => old j ?_ ?_ ?_, cell_, ?_⟩
  rotate_left
  · show _ ≤ (whole regions ++ [(first.toNat, size.toNat)]).length
    rw [List.length_append]; omega
  · rw [old 0 (by decide) (by decide) (by omega)]; exact z
  · unfold Other at o; omega
  · unfold Other at o; omega
  · unfold Other at o; omega
  · rw [← hm, Mem.rounds_put, write_rounds, d']; omega
  show Tables m4 base (whole regions ++ [(first.toNat, size.toNat)]) n access
  exact {
    count := by rw [rd, ite_eq_left rfl, n1, List.length_append]; rfl
    fits := by rw [List.length_append, List.length_singleton]; omega
    root := rfl
    rows := fun v r hv => by
      rcases last hv with ⟨lt, hv⟩ | ⟨rfl, rfl⟩
      · rw [row_ v lt]; exact t.rows v r hv
      · unfold rowOf
        rw [rd, rd, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    leaves := fun v r hv i hi un => by
      rcases last hv with ⟨lt, hv⟩ | ⟨rfl, rfl⟩
      · rw [cell_ v lt i hi]
        exact t.leaves v r hv i hi (un.imp id fun un h => un (List.mem_append_left _ h))
      · unfold cellAt
        rw [rd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), d, ite_eq_left (by omega), Nat.add_sub_cancel_left]
        have i2 : i * size.toNat ≤ 511 * size.toNat := Nat.mul_le_mul_right _ (by omega)
        have e1 : first + UInt64.ofNat i * size = UInt64.ofNat (page (first.toNat, size.toNat) i) := by
          have := f.1
          dsimp only at this
          unfold page
          rw [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_mul, ofNat_small (by omega),
            ofNat_small (by dsimp only; omega)]
          dsimp only
          omega
        have := ev.region f (by simp [whole]) new (page (first.toNat, size.toNat) i)
          (by unfold page; omega) (by unfold page; dsimp only; omega)
        unfold entry
        rw [e1, this]
        dsimp only
        rw [UInt64.ofNat_toNat]
    links := fun v r hv i hi ne x hx => by
      rcases last hv with ⟨lt, hv⟩ | ⟨rfl, rfl⟩
      · rcases last hx with ⟨xl, hx⟩ | ⟨rfl, hy⟩
        · rw [cell_ v lt i hi, old _ (by omega) (by omega) (by omega),
            old _ (by omega) (by omega) (by omega)]
          exact t.links v r hv i hi ne x hx
        · have h1 : page r i = first.toNat := (Prod.mk.inj hy).1
          have h2 : r.2 / 512 = size.toNat := (Prod.mk.inj hy).2
          obtain ⟨rfl, rfl⟩ := s.parent (get_mem hv) ha hi il ne
            (by rw [congrArg Prod.snd a']; dsimp only; omega)
            (h1.trans pg.symm) (h2.trans asz.symm)
          cases get_once s hv hu
          refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
          rw [rd, rd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
          exact ⟨place_, link_⟩
      · exact absurd (get_mem hx) ((s.fresh f new hi).resolve_left ne) }

end LeanBoot.Core.Mapping

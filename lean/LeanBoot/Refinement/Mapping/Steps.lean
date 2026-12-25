-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Mapping.Changes
import LeanBoot.Refinement.Mapping.Walk

/-!
# Page mapping: the parts of a call

`Inv` is what holds between two calls, and `Did` what one call does. A call first looks and may
refuse, which changes no table (`did_same`). Then it changes a range (`change_did`).
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping
open Mem (word put)

variable {w : UInt64} {m m1 m' : Mem w} {base : Nat} {s s' : State}

/-- The core's number for a stage. -/
def stageNum : Stage → UInt64
  | .telling => 0
  | .hiding => 1
  | .ready => 2
  | .closed => 3

/-- The core's number for an answer. -/
def answerNum : Answer → UInt64
  | .done => 0
  | .order => 1
  | .range => 2
  | .full => 3
  | .unfit => 4
  | .inRam => 5
  | .firmware => 6
  | .tree => 7

theorem stageNum_inj {a b : Stage} (h : stageNum a = stageNum b) : a = b := by
  revert h; cases a <;> cases b <;> decide

theorem answerNum_inj {a b : Answer} (h : answerNum a = answerNum b) : a = b := by
  revert h; cases a <;> cases b <;> decide

/-- What the words say besides the tables. -/
structure Told (m : Mem w) (base : Nat) (s : State) : Prop where
  /-- Where they are. -/
  place : (m.read 1).toNat = base
  /-- The stage. -/
  stage : m.read 4 = stageNum s.stage
  /-- How many ranges of RAM there are. -/
  count : (m.read 5).toNat = s.ram.length
  /-- They fit. -/
  fits : s.ram.length ≤ 256
  /-- Each is there. -/
  ram : ∀ j r, s.ram[j]? = some r → ramOf m j = r
  /-- The firmware. -/
  parts : s.layout = ⟨(m.read 6).toNat, (m.read 7).toNat, (m.read 8).toNat, (m.read 9).toNat,
    (m.read 10).toNat, (m.read 11).toNat⟩

/-- What every state has. -/
structure Good (s : State) : Prop where
  /-- The tables are well shaped. -/
  shaped : Shaped (whole s.regions)
  /-- Undivided entries are used alike. -/
  even : Even (whole s.regions) s.access
  /-- Nothing past the limit is mapped. -/
  high : ∀ p, 2 ^ 27 ≤ p → s.access p = .nothing
  /-- The firmware makes sense. -/
  layout : s.stage ≠ .closed → s.layout.good = true

/-- The tables are where the processor can find them, unless there never is more than one. -/
def Findable (m : Mem w) (base : Nat) (s : State) : Prop :=
  s.stage ≠ .closed ∨ s.regions ≠ [] → Placed m base

theorem Findable.many (f : Findable m base s) (h : 1 < (whole s.regions).length) :
    Placed m base :=
  f (.inr fun e => by rw [e] at h; exact absurd h (by decide))

/-- What holds between two calls. -/
structure Inv (m : Mem w) (base : Nat) (s : State) : Prop where
  /-- The words that are not about tables. -/
  told : Told m base s
  /-- The state makes sense. -/
  good : Good s
  /-- The tables, all linked. -/
  tables : Tables m base (whole s.regions) (whole s.regions).length s.access
  /-- They can be found. -/
  find : Findable m base s

theorem every_iff {first last : Nat} {f : Nat → Bool} :
    Spec.Mapping.every first last f = true ↔ ∀ p, first ≤ p → p < last → f p = true := by
  unfold Spec.Mapping.every
  simp only [List.all_eq_true, List.mem_range'_1]
  exact ⟨fun h p h1 h2 => h p ⟨h1, by omega⟩, fun h p hp => h p hp.1 (by omega)⟩

/-- What the calls so far leave of the use of pages. `LeanBoot.Refinement.Mapping.History` has
the rest. -/
structure Safe (s : State) : Prop where
  /-- No device is mapped before the firmware is placed. -/
  quiet : s.stage = .telling ∨ s.stage = .hiding → ∀ p, s.access p ≠ .device
  /-- What is memory is in a range that was told. -/
  known : ∀ p, s.access p ≠ .nothing → s.access p ≠ .device → ∃ r ∈ s.ram, r.1 ≤ p ∧ p < r.2

/-- A change that needs no care: it maps nothing before or after, or memory both times, or a
device. -/
def Mild (a b : Access) : Prop := a = .nothing ∨ b = .nothing ∨ (a = .device ↔ b = .device)

/-- What a call does. -/
structure Did (m m' : Mem w) (base : Nat) (s : State) (x : State × Answer) (most : Nat) : Prop where
  /-- The words that are not about tables. -/
  told : Told m' base x.1
  /-- The state makes sense. -/
  good : Good x.1
  /-- The tables. Those that the call made are not linked. -/
  tables : Tables m' base (whole x.1.regions) (whole s.regions).length x.1.access
  /-- They can be found. -/
  find : Findable m' base x.1
  /-- The answer. -/
  status : m'.read 0 = answerNum x.2
  /-- Word 3 says which tables are new. -/
  old : (m'.read 3).toNat = (whole s.regions).length
  /-- No table went. -/
  more : (whole s.regions).length ≤ (whole x.1.regions).length
  /-- Entries of the old tables are as they were, or changed mildly. -/
  cells : ∀ t r, (whole s.regions)[t]? = some r → ∀ i < 512, cellAt m' t i = cellAt m t i ∨
    (r.2 = 1 ∨ cellAt m t i % 4 ≠ 3) ∧
      ∃ a, cellAt m' t i = entry (page r i) r.2 a ∧ Mild (s.access (page r i)) a
  /-- How many rounds it took. -/
  rounds : m'.rounds ≤ m.rounds + most

/-- A call that has looked, and changed no table: the words, and the state so far. -/
structure Ready (m m1 : Mem w) (base : Nat) (s s' : State) (most : Nat) : Prop where
  /-- The words that are not about tables. -/
  told : Told m1 base s'
  /-- The same regions have tables. -/
  regions : s'.regions = s.regions
  /-- Every page is used as it was. -/
  access : s'.access = s.access
  /-- No closed state opens, and the firmware stays. -/
  stage : (s'.stage ≠ .closed → s.stage ≠ .closed) ∧ s'.layout = s.layout
  /-- The words of tables are as they were. -/
  words : ∀ j, j = 2 ∨ 32 ≤ j ∧ j < 1024 ∨ 1536 ≤ j → m1.read j = m.read j
  /-- Word 3 says that all tables are old. -/
  old : m1.read 3 = m.read 2
  /-- How many rounds it took. -/
  rounds : m1.rounds ≤ m.rounds + most

theorem Told.keep (t : Told m base s) (k : ∀ j, Other j → j ≠ 3 → m'.read j = m.read j) :
    Told m' base s where
  place := by rw [k 1 (.inl rfl) (by decide)]; exact t.place
  stage := by rw [k 4 (.inr (.inl (by omega))) (by decide)]; exact t.stage
  count := by rw [k 5 (.inr (.inl (by omega))) (by decide)]; exact t.count
  fits := t.fits
  ram j r h := by
    have := (List.getElem?_eq_some_iff.mp h).1
    have := t.fits
    rw [← t.ram j r h]; unfold ramOf
    rw [k _ (.inr (.inr (by omega))) (by omega), k _ (.inr (.inr (by omega))) (by omega)]
  parts := by
    rw [k 6 (.inr (.inl (by omega))) (by decide), k 7 (.inr (.inl (by omega))) (by decide),
      k 8 (.inr (.inl (by omega))) (by decide), k 9 (.inr (.inl (by omega))) (by decide),
      k 10 (.inr (.inl (by omega))) (by decide), k 11 (.inr (.inl (by omega))) (by decide)]
    exact t.parts

theorem Ready.good {n : Nat} (r : Ready m m1 base s s' n) (g : Good s) : Good s' :=
  ⟨by rw [r.regions]; exact g.shaped, by rw [r.regions, r.access]; exact g.even,
    by rw [r.access]; exact g.high,
    fun h => by rw [r.stage.2]; exact g.layout (r.stage.1 h)⟩

theorem Ready.tables {n : Nat} (r : Ready m m1 base s s' n) (i : Inv m base s) :
    Tables m1 base (whole s'.regions) (whole s.regions).length s'.access := by
  have t := i.tables
  have fits := t.fits
  have rl := room_le w
  rw [r.regions, r.access]
  exact {
    count := by rw [r.words 2 (.inl rfl)]; exact t.count
    fits := t.fits
    root := t.root
    rows := fun u x hu => by
      have := get_lt hu
      rw [← t.rows u x hu]; unfold rowOf
      rw [r.words _ (by omega), r.words _ (by omega)]
    leaves := fun u x hu i hi d => by
      rw [← t.leaves u x hu i hi d]; exact r.words _ (by omega)
    links := fun u x hu i hi d v hv => by
      have := get_lt hv
      unfold cellAt; rw [r.words _ (by omega), r.words _ (by omega), r.words _ (by omega)]
      exact t.links u x hu i hi d v hv }

theorem Ready.find {n : Nat} (r : Ready m m1 base s s' n) (i : Inv m base s) :
    Findable m1 base s' := by
  intro h
  have p := i.find (h.imp r.stage.1 fun h => by rw [← r.regions]; exact h)
  exact ⟨r.told.place, p.even, p.low⟩

/-- A call that changes no table. -/
theorem did_same {n : Nat} (i : Inv m base s) (r : Ready m m1 base s s' n) {a : Answer}
    (z : m1.read 0 = answerNum a) : Did m m1 base s (s', a) n where
  told := r.told
  good := r.good i.good
  tables := r.tables i
  find := r.find i
  status := z
  old := by rw [r.old]; exact i.tables.count
  more := by dsimp only; rw [r.regions]; exact Nat.le_refl _
  cells t x h j hj := .inl (r.words _ (by omega))
  rounds := r.rounds

theorem Ready.answer {n : Nat} (r : Ready m m1 base s s' n) (v : UInt64) :
    Ready m (put m1 0 v) base s s' n where
  told := r.told.keep fun j o _ => by
    rw [Mem.read_put]
    exact ite_eq_right (by unfold Other at o; simp only [UInt64.toNat_zero]; omega)
  regions := r.regions
  access := r.access
  stage := r.stage
  words j h := by
    rw [Mem.read_put, ite_eq_right (by simp only [UInt64.toNat_zero]; omega)]; exact r.words j h
  old := by rw [Mem.read_put]; exact (ite_eq_right (by decide)).trans r.old
  rounds := r.rounds

/-- A refusal. -/
theorem did_refuse {n : Nat} (i : Inv m base s) (r : Ready m m1 base s s' n) (a : Answer) :
    Did m (put m1 0 (answerNum a)) base s (s', a) n :=
  did_same i (r.answer _) (by rw [Mem.read_put]; exact ite_eq_left rfl)

/-- After more looking. -/
theorem Ready.more {n k : Nat} (r : Ready m m1 base s s' n)
    (h : ∀ j, j ≠ 12 → j ≠ 13 → j ≠ 14 → m'.read j = m1.read j) (h' : m'.rounds ≤ m1.rounds + k) :
    Ready m m' base s s' (n + k) where
  told := r.told.keep fun j o _ => h j (by unfold Other at o; omega) (by unfold Other at o; omega)
    (by unfold Other at o; omega)
  regions := r.regions
  access := r.access
  stage := r.stage
  words j o := (h j (by omega) (by omega) (by omega)).trans (r.words j o)
  old := (h 3 (by decide) (by decide) (by decide)).trans r.old
  rounds := by have := r.rounds; omega

theorem Ready.le {n k : Nat} (r : Ready m m1 base s s' n) (h : n ≤ k) : Ready m m1 base s s' k :=
  ⟨r.told, r.regions, r.access, r.stage, r.words, r.old, Nat.le_trans r.rounds (by omega)⟩

theorem Did.le {n k : Nat} {x : State × Answer} (d : Did m m1 base s x n) (h : n ≤ k) :
    Did m m1 base s x k :=
  ⟨d.told, d.good, d.tables, d.find, d.status, d.old, d.more, d.cells,
    Nat.le_trans d.rounds (by omega)⟩

theorem begin_read (j : Nat) : (begin m).read j =
    if j = 3 then m.read 2 else if j = 0 then 0 else m.read j := by
  unfold begin
  simp only [Mem.read_put, Mem.word_eq]
  rfl

theorem begin_ready (i : Inv m base s) : Ready m (begin m) base s s 0 where
  told := i.told.keep fun j o h => by
    rw [begin_read, ite_eq_right h, ite_eq_right (by unfold Other at o; omega)]
  regions := rfl
  access := rfl
  stage := ⟨id, rfl⟩
  words j h := by rw [begin_read, ite_eq_right (by omega), ite_eq_right (by omega)]
  old := by rw [begin_read]; exact ite_eq_left rfl
  rounds := Nat.le_refl _

theorem begin_zero : (begin m).read 0 = 0 := by
  rw [begin_read]; exact (ite_eq_right (by decide)).trans (ite_eq_left rfl)

/-! ## Giving tables, and changing a range -/

theorem at_front {l l' : List (Nat × Nat)} (h : l <+: l') {t : Nat} {r : Nat × Nat}
    (e : l[t]? = some r) : l'[t]? = some r := by
  obtain ⟨x, rfl⟩ := h
  rw [List.getElem?_append_left (get_lt e)]; exact e

/-- After tables were given for some edges. -/
theorem cut_step {n : Nat} (i : Inv m base s) (r : Ready m m1 base s s' n) (z : m1.read 0 = 0)
    (p : Placed m1 base) {edges : List UInt64} (he : ∀ e ∈ edges, e.toNat ≤ 2 ^ 27) :
    let x := cuts (room w) s'.regions (edges.map UInt64.toNat)
    Did m (edges.foldl cut m1) base s ({ s' with regions := x.1 }, if x.2 then .done else .full)
      (n + 2016 * edges.length) ∧ whole s.regions <+: whole x.1 ∧
      (∀ t < (whole s.regions).length, ∀ j < 512, cellAt (edges.foldl cut m1) t j = cellAt m t j) ∧
      Placed (edges.foldl cut m1) base ∧
      (x.2 = true → ∀ e ∈ edges, Cut (whole x.1) e.toNat) := by
  intro x
  have g := r.good i.good
  have gv := cuts_did (r.tables i) p g.shaped g.even (by rw [r.regions]; exact Nat.le_refl _) z he
  obtain ⟨c1, c2⟩ := cuts_gave (room := room w) (edges := edges.map UInt64.toNat) g.shaped g.even
    (by simpa using he)
  have same : ∀ t < (whole s.regions).length, ∀ j < 512,
      cellAt (edges.foldl cut m1) t j = cellAt m t j := fun t ht j hj =>
    (gv.cells t (by rw [r.regions]; exact ht) j hj).trans (r.words _ (by omega))
  have pl := p.keep gv.kept
  refine ⟨?_, by rw [← r.regions]; exact c1.behind, same, pl, fun h e he => c2 h _
    (List.mem_map_of_mem he)⟩
  exact {
    told := by
      have k := r.told.keep fun j o _ => gv.kept j o
      exact ⟨k.place, k.stage, k.count, k.fits, k.ram, k.parts⟩
    good := ⟨c1.shaped, c1.even, g.high, g.layout⟩
    tables := gv.tables
    find := fun _ => pl
    status := by
      rw [gv.status]
      show _ = answerNum (if x.2 then .done else .full)
      by_cases h : x.2 = true
      · rw [ite_eq_left h, ite_eq_left h]; rfl
      · rw [ite_eq_right h, ite_eq_right h]; rfl
    old := by rw [gv.kept 3 (.inr (.inl (by omega))), r.old]; exact i.tables.count
    more := Nat.le_trans (Nat.le_of_eq (by rw [r.regions])) gv.more
    cells := fun t y h j hj => .inl (same t (get_lt h) j hj)
    rounds := by have := gv.rounds; have := r.rounds; omega }

/-- One change of the use of a range between cut edges, by a call that has done `x` so far. -/
theorem fill_step {n : Nat} {x : State} {a0 : Answer} (d : Did m m1 base s (x, a0) n)
    (pl : Placed m1 base) (pre : whole s.regions <+: whole x.regions) {first last : UInt64}
    (a : Access) (hl : last.toNat ≤ 2 ^ 27) (c : Cut (whole x.regions) first.toNat)
    (c' : Cut (whole x.regions) last.toNat)
    (mild : ∀ p, first.toNat ≤ p → p < last.toNat → Mild (s.access p) a) :
    Did m (fill m1 first last (num a)) base s (x.fill first.toNat last.toNat a, a0) (n + 127224) ∧
      Placed (fill m1 first last (num a)) base := by
  have f := fill_tables d.tables pl d.good.shaped a hl c c'
  have kept : ∀ j, Other j → (fill m1 first last (num a)).read j = m1.read j := fun j o =>
    f.low j (by unfold Other at o; omega)
  have pl' := pl.keep kept
  refine ⟨?_, pl'⟩
  exact {
    told := by
      have k := d.told.keep fun j o _ => kept j o
      exact ⟨k.place, k.stage, k.count, k.fits, k.ram, k.parts⟩
    good := ⟨d.good.shaped, d.good.even.fill d.good.shaped a c c', fun p hp => by
      show (if _ then _ else _) = _
      rw [ite_eq_right (by omega)]; exact d.good.high p hp, d.good.layout⟩
    tables := f.tables
    find := fun _ => pl'
    status := (f.low 0 (by decide)).trans d.status
    old := by rw [f.low 3 (by decide)]; exact d.old
    more := d.more
    cells := fun t r h j hj => by
      have now := f.cells t r (at_front pre h) j hj
      have before := d.cells t r h j hj
      obtain ⟨z0, z1⟩ := d.good.shaped.sizes (get_mem (at_front pre h))
      rcases now with e | ⟨h1, h2, ne, e⟩
      · rw [e]; exact before
      · refine .inr ⟨?_, a, e, mild _ h1 (by omega)⟩
        rcases before with b | ⟨b, -⟩
        · rw [← b]; exact ne
        · exact b
    rounds := Nat.le_trans f.rounds (by
      rw [← Nat.add_assoc]; exact Nat.add_le_add_right d.rounds _) }

/-- A change of a range, with the tables that it takes. -/
theorem change_did {n : Nat} (i : Inv m base s) (r : Ready m m1 base s s' n) (z : m1.read 0 = 0)
    {first last : UInt64} (p : first < last → Placed m1 base) (a : Access)
    (hl : last.toNat ≤ 2 ^ 27)
    (mild : ∀ p, first.toNat ≤ p → p < last.toNat → Mild (s.access p) a) :
    Did m (change m1 first last (num a)) base s
      (s'.change (room w) first.toNat last.toNat a) (n + 131256) := by
  unfold change State.change
  by_cases h : first < last
  · have h' := UInt64.lt_iff_toNat_lt.mp h
    have low : first.toNat ≤ 2 ^ 27 := by omega
    rw [ite_eq_left h, ite_eq_right (show ¬ last.toNat ≤ first.toNat by omega)]
    obtain ⟨d, pre, -, pl, c⟩ := cut_step i r z (p h) (edges := [first, last]) (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | exact low | exact hl)
    simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil] at d pre pl c
    dsimp only
    have st := d.status
    rw [Mem.word_eq, nat0]
    by_cases y : (cuts (room w) s'.regions [first.toNat, last.toNat]).2 = true
    · rw [ite_eq_left y] at st d
      rw [ite_eq_left (show (cut (cut m1 first) last).read 0 = 0 from st), ite_eq_left y]
      exact (fill_step d pl pre a hl (c y _ (by simp)) (c y _ (by simp)) mild).1.le (by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left (show 2016 * 2 + 127224 ≤ 131256 by decide) n)
    · rw [ite_eq_right y] at st d
      rw [ite_eq_right (by rw [st]; exact (by decide : ¬ (3 : UInt64) = 0)), ite_eq_right y]
      exact d.le (Nat.add_le_add_left (show 2016 * 2 ≤ 131256 by decide) n)
  · have h' := mt UInt64.lt_iff_toNat_lt.mpr h
    rw [ite_eq_right h, ite_eq_left (by omega)]
    exact (did_same (a := .done) i r z).le (by omega)

end LeanBoot.Core.Mapping

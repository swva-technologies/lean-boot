-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Fat.Opened

/-!
# FAT volumes: following a chain

Each round of the core's loop does one step of the specification, and no number of the core
wraps round.
-/

namespace LeanBoot.Core.Fat

open LeanBoot.Spec.Fat (Geometry Walk Run Next Sound window)

variable {n w : UInt64}

/-- How far a chain was followed, as the words say. -/
noncomputable def walk (m : Mem w) : Walk where
  directory := m.read 11 = 1
  cluster := (m.read 12).toNat
  index := (m.read 13).toNat
  first := (m.read 14).toNat
  from_ := (m.read 15).toNat
  to := (m.read 16).toNat
  finished := m.read 17 = 1

/-- What the words answer about a chain. -/
noncomputable def answer (m : Mem w) : Next :=
  if m.read 0 = 0 then
    .run ⟨(m.read 18).toNat, (m.read 19).toNat, (m.read 20).toNat, (m.read 21).toNat⟩ (walk m)
  else if m.read 0 = 1 then
    .table (m.read 18).toNat (m.read 19).toNat (m.read 20).toNat (walk m)
  else if m.read 0 = 2 then .finished (walk m)
  else .refused

/-- What keeps the core's numbers from wrapping round. -/
structure Steady (g : Geometry) (k : Walk) : Prop where
  /-- Clusters are numbers of 32 bits. -/
  cluster : k.cluster < 4294967296
  /-- The first of the run too. -/
  first : k.first < 4294967296
  /-- It was looked at before, unless the run is new. -/
  run : k.first = k.cluster ∨ 2 ≤ k.first
  /-- The place is one that a file can have. -/
  place : k.index * g.cluster < 4294967296
  /-- Something is left to read of a file. -/
  file : k.directory = false → k.from_ < k.to ∧ k.to < 4294967296
  /-- Of a directory everything before the run was read. -/
  tree : k.directory = true → k.from_ ≤ k.index * g.cluster

/-- What two of the numbers of an accepted volume give. -/
theorem sound_sizes {blocks : Nat} {g : Geometry} (s : Sound blocks g) :
    512 ≤ g.sector ∧ g.sector ≤ 4096 ∧ 512 ≤ g.cluster ∧ g.cluster ≤ 524288 ∧
      window / g.sector * g.sector = window := by
  have h := s.sector
  have l := sector_le h
  have m1 : 1 * g.sector ≤ g.each * g.sector := Nat.mul_le_mul_right _ s.each.1
  have m2 : g.each * g.sector ≤ 128 * 4096 := Nat.mul_le_mul s.each.2 l.2
  refine ⟨l.1, l.2, ?_, m2, ?_⟩
  · unfold Geometry.cluster; omega
  · simp only [Spec.Fat.sectorSizes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> rw [h] <;> rfl

/-! ## One entry of the table -/

theorem entry_did (t : Input n) (g : Geometry) (bits cluster place : UInt64)
    (hb : bits.toNat = g.bits) (h : place.toNat < 8192) :
    (entry t bits cluster place).toNat = g.entry cluster.toNat t.view place.toNat := by
  have c1 : bits = 32 ↔ g.bits = 32 := by rw [← hb, ← UInt64.toNat_inj]; exact Iff.rfl
  have c2 : bits = 16 ↔ g.bits = 16 := by rw [← hb, ← UInt64.toNat_inj]; exact Iff.rfl
  have c3 : cluster % 2 = 1 ↔ cluster.toNat % 2 = 1 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod]; exact Iff.rfl
  have e2 : (pair t place).toNat = t.view.little place.toNat 2 := pair_eq t place (by omega)
  have e4 : (load t place).toNat = t.view.little place.toNat 4 := load_eq t place (by omega)
  unfold entry Geometry.entry
  rw [ite_toNat c1, ite_toNat c2, ite_toNat c3, UInt64.toNat_div, UInt64.toNat_mod,
    UInt64.toNat_and, e2, e4]
  show (if _ then t.view.little place.toNat 4 &&& (2 ^ 28 - 1) else _) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem entry_lt (g : Geometry) (cluster : Nat) (b : Bytes) (place : Nat) :
    g.entry cluster b place < 4294967296 := by
  have b2 : b.little place 2 < 65536 := little_lt b 2 place
  unfold Geometry.entry
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem mark_did (g : Geometry) (bits next : UInt64) (hb : bits.toNat = g.bits) :
    mark bits ≤ next ↔ g.isEnd next.toNat = true := by
  have c1 : bits = 32 ↔ g.bits = 32 := by rw [← hb, ← UInt64.toNat_inj]; exact Iff.rfl
  have c2 : bits = 16 ↔ g.bits = 16 := by rw [← hb, ← UInt64.toNat_inj]; exact Iff.rfl
  unfold mark Geometry.isEnd
  rw [UInt64.le_iff_toNat_le, ite_toNat c1, ite_toNat c2, decide_eq_true_iff]
  exact Iff.rfl

/-! ## The parts of an answer -/

/-- Only the answer changed. -/
structure Same (m m' : Mem w) : Prop where
  /-- What is known of the volume stays. -/
  geometry : geometry m' = geometry m
  /-- No round was counted. -/
  rounds : m'.rounds = m.rounds

theorem move_did (m : Mem w) (cluster index first from_ finished : UInt64) :
    walk (move m cluster index first from_ finished) =
      { walk m with
        cluster := cluster.toNat, index := index.toNat, first := first.toNat,
        from_ := from_.toNat, finished := finished = 1 } ∧
    Same m (move m cluster index first from_ finished) ∧
    (∀ j, j = 0 ∨ 18 ≤ j → (move m cluster index first from_ finished).read j = m.read j) := by
  refine ⟨by simp [walk, move], ⟨by simp [geometry, move], by simp [move]⟩, fun j hj => ?_⟩
  simp only [move, Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

theorem run_did {blocks : Nat} {m : Mem w} (s : Sound blocks (geometry m))
    {to : UInt64} (h1 : 2 ≤ (walk m).first) (h2 : (walk m).first < 4294967296)
    (h3 : (walk m).from_ < to.toNat) (h4 : to.toNat < 4300000000) :
    (run m to).read 0 = 0 ∧
    (⟨((run m to).read 18).toNat, ((run m to).read 19).toNat, ((run m to).read 20).toNat,
      ((run m to).read 21).toNat⟩ : Run) = (geometry m).run (walk m) to.toNat ∧
    walk (run m to) = walk m ∧ Same m (run m to) := by
  obtain ⟨l1, l2, l3, l4, -⟩ := sound_sizes s
  have small := s.small
  have each := s.each
  have r : ∀ x : UInt64, x.toNat < 2 ^ 64 := fun x => x.toNat_lt
  have m1 : ((walk m).first - 2) * (geometry m).each ≤ 4294967296 * 128 :=
    Nat.mul_le_mul (by omega) each.2
  have m2 : (walk m).from_ % (geometry m).cluster / (geometry m).sector ≤ 4300000000 :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (Nat.mod_le _ _) (by omega))
  have m3 : (walk m).from_ % (geometry m).sector < (geometry m).sector :=
    Nat.mod_lt _ (by omega)
  have d1 : (geometry m).dataStart < 4294967296 := by omega
  unfold Geometry.run
  -- From here on the words have names.
  have g2 : (m.read 2).toNat = (geometry m).sector := rfl
  have g3 : (m.read 3).toNat = (geometry m).each := rfl
  have g8 : (m.read 8).toNat = (geometry m).dataStart := rfl
  have g14 : (m.read 14).toNat = (walk m).first := rfl
  have g15 : (m.read 15).toNat = (walk m).from_ := rfl
  have gc : (geometry m).cluster = (geometry m).each * (geometry m).sector := rfl
  have w1 : (m.read 14 - 2).toNat = (walk m).first - 2 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [g14]; exact h1)), g14]; rfl
  have w2 : ((m.read 14 - 2) * m.read 3).toNat =
      ((walk m).first - 2) * (geometry m).each := by
    rw [UInt64.toNat_mul, w1, g3, Nat.mod_eq_of_lt (by omega)]
  have w3 : (m.read 3 * m.read 2).toNat = (geometry m).cluster := by
    rw [UInt64.toNat_mul, g3, g2, ← gc, Nat.mod_eq_of_lt (by omega)]
  have w4 : (m.read 15 % (m.read 3 * m.read 2) / m.read 2).toNat =
      (walk m).from_ % (geometry m).cluster / (geometry m).sector := by
    rw [UInt64.toNat_div, UInt64.toNat_mod, w3, g2, g15]
  have w5 : (m.read 8 + (m.read 14 - 2) * m.read 3).toNat =
      (geometry m).dataStart + ((walk m).first - 2) * (geometry m).each := by
    rw [UInt64.toNat_add, w2, g8, Nat.mod_eq_of_lt (by omega)]
  have w6 : (m.read 8 + (m.read 14 - 2) * m.read 3 +
      m.read 15 % (m.read 3 * m.read 2) / m.read 2).toNat =
      (geometry m).dataStart + ((walk m).first - 2) * (geometry m).each +
        (walk m).from_ % (geometry m).cluster / (geometry m).sector := by
    rw [UInt64.toNat_add, w5, w4, Nat.mod_eq_of_lt (by omega)]
  have w7 : (to - m.read 15).toNat = to.toNat - (walk m).from_ := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [g15]; omega)), g15]
  have w8 : (m.read 15 % m.read 2).toNat = (walk m).from_ % (geometry m).sector := by
    rw [UInt64.toNat_mod, g2, g15]
  have w9 : (m.read 15 % m.read 2 + (to - m.read 15) + m.read 2 - 1).toNat =
      (walk m).from_ % (geometry m).sector + (to.toNat - (walk m).from_) +
        (geometry m).sector - 1 := by
    have a : (m.read 15 % m.read 2 + (to - m.read 15) + m.read 2).toNat =
        (walk m).from_ % (geometry m).sector + (to.toNat - (walk m).from_) +
          (geometry m).sector := by
      rw [UInt64.toNat_add, UInt64.toNat_add, w8, w7, g2,
        Nat.mod_eq_of_lt (a := _ + (to.toNat - _)) (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
      (by rw [a, UInt64.toNat_one]; omega)), a]; rfl
  refine ⟨by simp [run], ?_, by simp [walk, run], ⟨by simp [geometry, run], by simp [run]⟩⟩
  simp only [run, Mem.word_eq, Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.reduceEqDiff, ite_true, ite_false]
  rw [w6, UInt64.toNat_div, w9, g2, w8, w7]

theorem ask_did {blocks : Nat} {m : Mem w} (s : Sound blocks (geometry m)) {number : UInt64}
    (h : number.toNat * window < (geometry m).tableSectors * (geometry m).sector) :
    (ask m number).read 0 = 1 ∧
    ((ask m number).read 18).toNat = number.toNat ∧
    ((ask m number).read 19).toNat = (geometry m).tableStart +
      number.toNat * (window / (geometry m).sector) ∧
    ((ask m number).read 20).toNat = min (window / (geometry m).sector)
      ((geometry m).tableSectors - number.toNat * (window / (geometry m).sector)) ∧
    walk (ask m number) = walk m ∧ Same m (ask m number) := by
  obtain ⟨l1, l2, -, -, l5⟩ := sound_sizes s
  have small := s.small
  have table := s.table
  have root := s.root
  have g2 : (m.read 2).toNat = (geometry m).sector := rfl
  have g4 : (m.read 4).toNat = (geometry m).tableStart := rfl
  have g5 : (m.read 5).toNat = (geometry m).tableSectors := rfl
  have w1 : (8192 / m.read 2).toNat = window / (geometry m).sector := by
    rw [UInt64.toNat_div, g2]; rfl
  have lt : number.toNat * (window / (geometry m).sector) < (geometry m).tableSectors := by
    refine Nat.lt_of_mul_lt_mul_right (a := (geometry m).sector) ?_
    rw [Nat.mul_assoc, l5]; exact h
  have w2 : (number * (8192 / m.read 2)).toNat =
      number.toNat * (window / (geometry m).sector) := by
    rw [UInt64.toNat_mul, w1, Nat.mod_eq_of_lt (by omega)]
  have w3 : (m.read 5 - number * (8192 / m.read 2)).toNat =
      (geometry m).tableSectors - number.toNat * (window / (geometry m).sector) := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [w2, g5]; omega)), w2, g5]
  have w4 : (m.read 4 + number * (8192 / m.read 2)).toNat = (geometry m).tableStart +
      number.toNat * (window / (geometry m).sector) := by
    rw [UInt64.toNat_add, w2, g4, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by simp [ask], by simp [ask], ?_, ?_, by simp [walk, ask],
    ⟨by simp [geometry, ask], by simp [ask]⟩⟩
  · simp only [ask, Mem.word_eq, Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      Nat.reduceEqDiff, ite_true, ite_false]
    exact w4
  · simp only [ask, Mem.word_eq, Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      ite_true]
    rw [ite_toNat UInt64.le_iff_toNat_le, w1, w3]
    split <;> omega

/-! ## One round -/

/-- What a round leaves behind, if it is to answer `total`. -/
def Looked (m : Mem w) (rest : Walk → Next) (total : Next) : Round w → Prop
  | .again _ m' => Same m m' ∧ m'.read 0 = 3 ∧
      ((walk m').finished = false → Steady (geometry m) (walk m')) ∧ rest (walk m') = total
  | .stop m' => Same m m' ∧ answer m' = total ∧
      ((walk m').finished = false → m'.read 0 ≠ 3 → Steady (geometry m) (walk m'))

theorem link_did {blocks : Nat} {m : Mem w} (s : Sound blocks (geometry m)) (h0 : m.read 0 = 3)
    (st : Steady (geometry m) (walk m)) (hf : (walk m).finished = false)
    (h2 : 2 ≤ (walk m).cluster) {cluster index stop next : UInt64}
    (ec : cluster.toNat = (walk m).cluster) (ei : index.toNat = (walk m).index)
    (es : stop.toNat = ((walk m).index + 1) * (geometry m).cluster)
    (hn : next.toNat < 4294967296) (hl : stop.toNat < 4294967296)
    (more : (walk m).directory = false → stop.toNat < (walk m).to) (rest : Walk → Next) :
    Looked m rest (
      if (walk m).directory ∧ (geometry m).isEnd next.toNat then
        .run ((geometry m).run (walk m) stop.toNat)
          { walk m with from_ := stop.toNat, first := (walk m).cluster, finished := true }
      else if stop.toNat ≤ (walk m).from_ then
        rest { walk m with
          cluster := next.toNat, index := (walk m).index + 1, first := next.toNat }
      else if next.toNat = (walk m).cluster + 1 then
        rest { walk m with cluster := next.toNat, index := (walk m).index + 1 }
      else .run ((geometry m).run (walk m) stop.toNat) { walk m with
          cluster := next.toNat, index := (walk m).index + 1, first := next.toNat,
          from_ := stop.toNat }) (link m cluster index stop next) := by
  obtain ⟨-, -, l3, l4, -⟩ := sound_sizes s
  have g15 : (m.read 15).toNat = (walk m).from_ := rfl
  have g14 : (m.read 14).toNat = (walk m).first := rfl
  have b14 := st.first
  have hr : 2 ≤ (walk m).first := by rcases st.run with r | r <;> omega
  have hs : ((walk m).index + 1) * (geometry m).cluster =
      (walk m).index * (geometry m).cluster + (geometry m).cluster := Nat.succ_mul _ _
  have place := st.place
  have hi : (walk m).index ≤ (walk m).index * (geometry m).cluster :=
    Nat.le_mul_of_pos_right _ (by omega)
  have ei' : (index + 1).toNat = (walk m).index + 1 := by
    rw [UInt64.toNat_add, ei, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have c1 : (m.word 11 = 1 ∧ mark (m.word 1) ≤ next) ↔
      ((walk m).directory = true ∧ (geometry m).isEnd next.toNat = true) := by
    rw [mark_did (geometry m) (m.word 1) next (by rw [Mem.word_eq]; rfl)]
    simp [walk]
  have c2 : stop ≤ m.word 15 ↔ stop.toNat ≤ (walk m).from_ := by
    rw [UInt64.le_iff_toNat_le, Mem.word_eq]; exact Iff.rfl
  have c3 : next = cluster + 1 ↔ next.toNat = (walk m).cluster + 1 := by
    have := st.cluster
    rw [← UInt64.toNat_inj, UInt64.toNat_add, ec, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  -- What stays true of the place after the next link.
  have on : ∀ {f p : Nat}, f < 4294967296 → (f = next.toNat ∨ 2 ≤ f) →
      ((walk m).directory = false → p < (walk m).to) →
      ((walk m).directory = true → p ≤ stop.toNat) →
      Steady (geometry m) { walk m with
        cluster := next.toNat, index := (walk m).index + 1, first := f, from_ := p } :=
    fun a b c d =>
    ⟨hn, a, b, by rw [← es]; exact hl, fun x => ⟨c x, (st.file x).2⟩, fun x => by
      rw [← es]; exact d x⟩
  unfold link
  by_cases a : m.word 11 = 1 ∧ mark (m.word 1) ≤ next
  · rw [ite_eq_left a, ite_eq_left (c1.mp a)]
    have dir := (c1.mp a).1
    have lt : (walk m).from_ < stop.toNat := by have := st.tree dir; omega
    obtain ⟨r0, r1, r2, r3⟩ := run_did s (to := stop) hr b14 lt (by omega)
    obtain ⟨v0, v1, v2⟩ := move_did (run m stop) cluster index cluster stop 1
    refine ⟨⟨v1.geometry.trans r3.geometry, v1.rounds.trans r3.rounds⟩, ?_, ?_⟩
    · unfold answer
      rw [v2 0 (.inl rfl), ite_eq_left r0, v2 18 (.inr (by decide)), v2 19 (.inr (by decide)),
        v2 20 (.inr (by decide)), v2 21 (.inr (by decide)), r1, v0, r2]
      simp [ec, ei]
    · rw [v0]; intro x; simp at x
  · rw [ite_eq_right a, ite_eq_right (mt c1.mpr a)]
    by_cases b : stop ≤ m.word 15
    · rw [ite_eq_left b, ite_eq_left (c2.mp b)]
      obtain ⟨v0, v1, v2⟩ := move_did m next (index + 1) next (m.word 15) 0
      have e : walk (move m next (index + 1) next (m.word 15) 0) = { walk m with
          cluster := next.toNat, index := (walk m).index + 1, first := next.toNat } := by
        rw [v0, ei', Mem.word_eq]; simp [hf]; rfl
      refine ⟨v1, (v2 0 (.inl rfl)).trans h0, fun _ => ?_, by rw [e]⟩
      rw [e]
      exact on hn (.inl rfl) (fun x => (st.file x).1) (fun x => by have := st.tree x; omega)
    · rw [ite_eq_right b, ite_eq_right (mt c2.mpr b)]
      have b' := mt c2.mpr b
      by_cases c : next = cluster + 1
      · rw [ite_eq_left c, ite_eq_left (c3.mp c)]
        obtain ⟨v0, v1, v2⟩ := move_did m next (index + 1) (m.word 14) (m.word 15) 0
        have e : walk (move m next (index + 1) (m.word 14) (m.word 15) 0) = { walk m with
            cluster := next.toNat, index := (walk m).index + 1 } := by
          rw [v0, ei', Mem.word_eq, Mem.word_eq]; simp [hf]; exact ⟨rfl, rfl⟩
        refine ⟨v1, (v2 0 (.inl rfl)).trans h0, fun _ => ?_, by rw [e]⟩
        rw [e]
        exact on b14 (.inr hr) (fun x => (st.file x).1) (fun x => by have := st.tree x; omega)
      · rw [ite_eq_right c, ite_eq_right (mt c3.mpr c)]
        obtain ⟨r0, r1, r2, r3⟩ := run_did s (to := stop) hr b14 (by omega) (by omega)
        obtain ⟨v0, v1, v2⟩ := move_did (run m stop) next (index + 1) next stop 0
        have e : walk (move (run m stop) next (index + 1) next stop 0) = { walk m with
            cluster := next.toNat, index := (walk m).index + 1, first := next.toNat,
            from_ := stop.toNat } := by
          rw [v0, ei', r2]; simp [hf]
        refine ⟨⟨v1.geometry.trans r3.geometry, v1.rounds.trans r3.rounds⟩, ?_, fun _ _ => ?_⟩
        · unfold answer
          rw [v2 0 (.inl rfl), ite_eq_left r0, v2 18 (.inr (by decide)),
            v2 19 (.inr (by decide)), v2 20 (.inr (by decide)), v2 21 (.inr (by decide)), r1, e]
        · rw [e]
          exact on hn (.inl rfl) more (fun _ => Nat.le_refl _)

theorem look_did (t : Input n) (number : UInt64) {blocks : Nat} {m : Mem w}
    (s : Sound blocks (geometry m)) (h0 : m.read 0 = 3)
    (st : (walk m).finished = false → Steady (geometry m) (walk m)) (most : Nat) :
    Looked m ((geometry m).follow number.toNat t.view most)
      ((geometry m).follow number.toNat t.view (most + 1) (walk m)) (look t number m) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := sound_sizes s
  rw [Geometry.follow]
  unfold look
  dsimp only
  have c0 : m.word 17 = 1 ↔ (walk m).finished = true := by simp [walk]
  by_cases f : m.word 17 = 1
  · rw [ite_eq_left f, ite_eq_left (c0.mp f)]
    have e : walk (m.put 0 2) = walk m := by simp [walk]
    refine ⟨⟨by simp [geometry], by simp⟩, ?_, fun x => ?_⟩
    · unfold answer
      rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left (by simp), e]
    · rw [e, c0.mp f] at x; cases x
  rw [ite_eq_right f, ite_eq_right (mt c0.mpr f)]
  have hf : (walk m).finished = false := Bool.eq_false_iff.mpr (mt c0.mpr f)
  have st := st hf
  have stays : Looked m ((geometry m).follow number.toNat t.view most) .refused (.stop m) := by
    refine ⟨⟨rfl, rfl⟩, ?_, fun _ x => absurd h0 x⟩
    unfold answer
    rw [h0]; rfl
  have g9 : (m.word 9).toNat = (geometry m).clusters := by rw [Mem.word_eq]; rfl
  have g12 : (m.word 12).toNat = (walk m).cluster := by rw [Mem.word_eq]; rfl
  have g13 : (m.word 13).toNat = (walk m).index := by rw [Mem.word_eq]; rfl
  have g16 : (m.word 16).toNat = (walk m).to := by rw [Mem.word_eq]; rfl
  have g1 : (m.word 1).toNat = (geometry m).bits := by rw [Mem.word_eq]; rfl
  have hc := s.clusters
  have c1 : (m.word 12 < 2 ∨ m.word 9 + 2 ≤ m.word 12) ↔
      ((walk m).cluster < 2 ∨ (geometry m).clusters + 2 ≤ (walk m).cluster) := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_add, g9, g12]
    show _ ∨ ((geometry m).clusters + 2) % 2 ^ 64 ≤ _ ↔ _
    rw [Nat.mod_eq_of_lt (by omega)]; exact Iff.rfl
  by_cases g : m.word 12 < 2 ∨ m.word 9 + 2 ≤ m.word 12
  · rw [ite_eq_left g, ite_eq_left (c1.mp g)]; exact stays
  rw [ite_eq_right g, ite_eq_right (mt c1.mpr g)]
  have g' := mt c1.mpr g
  rw [not_or, Nat.not_lt, Nat.not_le] at g'
  have hs : ((walk m).index + 1) * (geometry m).cluster =
      (walk m).index * (geometry m).cluster + (geometry m).cluster := Nat.succ_mul _ _
  have place := st.place
  have hi : (walk m).index ≤ (walk m).index * (geometry m).cluster :=
    Nat.le_mul_of_pos_right _ (by omega)
  have es : ((m.word 13 + 1) * (m.word 3 * m.word 2)).toNat =
      ((walk m).index + 1) * (geometry m).cluster := by
    have e1 : (m.word 3 * m.word 2).toNat = (geometry m).cluster := by
      rw [UInt64.toNat_mul, Mem.word_eq, Mem.word_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt l4 (by decide))
    have e2 : (m.word 13 + 1).toNat = (walk m).index + 1 := by
      rw [UInt64.toNat_add, g13, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_mul, e1, e2, Nat.mod_eq_of_lt (by omega)]
  generalize (m.word 13 + 1) * (m.word 3 * m.word 2) = stop at es
  have c2 : (m.word 11 = 1 ∧ 2097152 < stop) ↔ ((walk m).directory = true ∧
      Spec.Fat.directoryMost < ((walk m).index + 1) * (geometry m).cluster) := by
    rw [UInt64.lt_iff_toNat_lt, es]
    simp only [walk, Mem.word_eq, decide_eq_true_eq]
    exact Iff.rfl
  by_cases d : m.word 11 = 1 ∧ 2097152 < stop
  · rw [ite_eq_left d, ite_eq_left (c2.mp d)]; exact stays
  rw [ite_eq_right d, ite_eq_right (mt c2.mpr d)]
  have d' := mt c2.mpr d
  have c3 : (m.word 11 ≠ 1 ∧ m.word 16 ≤ stop) ↔ (¬ (walk m).directory = true ∧
      (walk m).to ≤ ((walk m).index + 1) * (geometry m).cluster) := by
    rw [UInt64.le_iff_toNat_le, es, g16]
    simp only [walk, Mem.word_eq, decide_eq_true_eq]
    exact Iff.rfl
  by_cases l : m.word 11 ≠ 1 ∧ m.word 16 ≤ stop
  · rw [ite_eq_left l, ite_eq_left (c3.mp l)]
    have dir : (walk m).directory = false := Bool.eq_false_iff.mpr (c3.mp l).1
    have fl := st.file dir
    have hr : 2 ≤ (walk m).first := by rcases st.run with r | r <;> omega
    obtain ⟨r0, r1, r2, r3⟩ := run_did s (to := m.word 16) hr st.first (by rw [g16]; exact fl.1)
      (by rw [g16]; omega)
    obtain ⟨v0, v1, v2⟩ := move_did (run m (m.word 16)) (m.word 12) (m.word 13) (m.word 12)
      (m.word 16) 1
    refine ⟨⟨v1.geometry.trans r3.geometry, v1.rounds.trans r3.rounds⟩, ?_, ?_⟩
    · unfold answer
      rw [v2 0 (.inl rfl), ite_eq_left r0, v2 18 (.inr (by decide)), v2 19 (.inr (by decide)),
        v2 20 (.inr (by decide)), v2 21 (.inr (by decide)), r1, v0, r2, g12, g13, g16]
      simp
    · rw [v0]; intro x; simp at x
  rw [ite_eq_right l, ite_eq_right (mt c3.mpr l)]
  have l' := mt c3.mpr l
  have b32 : (geometry m).bits ≤ 32 := by rcases s.bits with b | b | b <;> omega
  have mul : (walk m).cluster * (geometry m).bits ≤ 4294967296 * 32 :=
    Nat.mul_le_mul (Nat.le_of_lt st.cluster) b32
  have ep : (m.word 12 * m.word 1 / 8).toNat = (geometry m).at_ (walk m).cluster := by
    rw [UInt64.toNat_div, UInt64.toNat_mul, g12, g1, Nat.mod_eq_of_lt (by omega)]; rfl
  generalize m.word 12 * m.word 1 / 8 = p at ep
  rw [← ep]
  have c4 : p / 8192 ≠ number ↔ p.toNat / window ≠ number.toNat := by
    rw [Ne, Ne, ← UInt64.toNat_inj, UInt64.toNat_div]; exact Iff.rfl
  by_cases a : p / 8192 ≠ number
  · rw [ite_eq_left a, ite_eq_left (c4.mp a)]
    have epw : (p / 8192).toNat = p.toNat / window := UInt64.toNat_div _ _
    have inside : (p / 8192).toNat * window < (geometry m).tableSectors * (geometry m).sector := by
      rw [epw]
      refine Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) ?_
      rw [ep]
      unfold Geometry.at_
      refine Nat.div_lt_of_lt_mul ?_
      rw [Nat.mul_comm 8]
      refine Nat.lt_of_lt_of_le ?_ s.covers
      exact Nat.mul_lt_mul_of_pos_right g'.2 (by rcases s.bits with b | b | b <;> omega)
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := ask_did s inside
    refine ⟨r5, ?_, fun _ _ => by rw [r4]; exact st⟩
    unfold answer
    rw [r0, ite_eq_right (by decide), ite_eq_left rfl, r1, r2, r3, r4, epw]
  · rw [ite_eq_right a, ite_eq_right (mt c4.mpr a)]
    have em : (p % 8192).toNat = p.toNat % window := UInt64.toNat_mod _ _
    have en : (entry t (m.word 1) (m.word 12) (p % 8192)).toNat =
        (geometry m).entry (walk m).cluster t.view (p.toNat % window) := by
      rw [entry_did t (geometry m) _ _ _ g1 (by rw [em]; exact Nat.mod_lt _ (by decide)), g12, em]
    have := link_did s h0 st hf g'.1 (next := entry t (m.word 1) (m.word 12) (p % 8192)) g12 g13 es
      (by rw [en]; exact entry_lt _ _ _ _) (by
        rw [es]
        by_cases dir : (walk m).directory = true
        · have : ¬ Spec.Fat.directoryMost < ((walk m).index + 1) * (geometry m).cluster :=
            fun x => d' ⟨dir, x⟩
          have e : Spec.Fat.directoryMost = 2097152 := rfl
          omega
        · have : ¬ (walk m).to ≤ ((walk m).index + 1) * (geometry m).cluster :=
            fun x => l' ⟨dir, x⟩
          have := (st.file (Bool.eq_false_iff.mpr dir)).2
          omega)
      (fun dir => by
        rw [es]
        exact Nat.not_le.mp fun x => l' ⟨by rw [dir]; decide, x⟩)
      ((geometry m).follow number.toNat t.view most)
    rw [en, es] at this
    exact this

/-- What a call to follow a chain does. -/
theorem follow_did (t : Input n) (number : UInt64) {blocks : Nat} {m : Mem w}
    (s : Sound blocks (geometry m))
    (st : (walk m).finished = false → Steady (geometry m) (walk m)) :
    answer (follow t number m) =
      (geometry m).follow number.toNat t.view Spec.Fat.links (walk m) ∧
    geometry (follow t number m) = geometry m ∧
    ((walk (follow t number m)).finished = false → answer (follow t number m) ≠ .refused →
      Steady (geometry m) (walk (follow t number m))) ∧
    (follow t number m).rounds ≤ m.rounds + Spec.Fat.links := by
  have e0 : geometry (m.put 0 3) = geometry m := by simp [geometry]
  have e1 : walk (m.put 0 3) = walk m := by simp [walk]
  have refused : ∀ {m' : Mem w}, m'.read 0 = 3 → answer m' = .refused := fun h => by
    unfold answer; rw [h]; rfl
  unfold follow
  refine loop_rule
    (P := fun left _ m' => geometry m' = geometry m ∧ m'.read 0 = 3 ∧
      ((walk m').finished = false → Steady (geometry m) (walk m')) ∧
      (geometry m).follow number.toNat t.view left (walk m') =
        (geometry m).follow number.toNat t.view Spec.Fat.links (walk m) ∧
      m'.rounds + left = m.rounds + Spec.Fat.links)
    (Q := fun m' => answer m' =
        (geometry m).follow number.toNat t.view Spec.Fat.links (walk m) ∧
      geometry m' = geometry m ∧
      ((walk m').finished = false → answer m' ≠ .refused → Steady (geometry m) (walk m')) ∧
      m'.rounds ≤ m.rounds + Spec.Fat.links)
    ?_ ?_ ⟨e0, by simp, by rw [e1]; exact st, by rw [e1]; rfl, by simp; rfl⟩
  · intro left x m' ⟨h1, h2, h3, h4, h5⟩
    have t1 : geometry m'.tick = geometry m := h1
    have d := look_did t number (m := m'.tick) (by rw [t1]; exact s) h2 (by rw [t1]; exact h3) left
    rw [t1] at d
    have t2 : walk m'.tick = walk m' := rfl
    rw [t2, h4] at d
    generalize look t number m'.tick = r at d
    cases r with
    | again y m2 =>
      obtain ⟨a, b, c, e⟩ := d
      rw [t1] at c
      refine ⟨a.geometry.trans t1, b, c, e, ?_⟩
      have := a.rounds
      rw [Mem.rounds_tick] at this
      omega
    | stop m2 =>
      obtain ⟨a, b, c⟩ := d
      rw [t1] at c
      refine ⟨b, a.geometry.trans t1, fun x y => c x fun z => y (refused z), ?_⟩
      have := a.rounds
      rw [Mem.rounds_tick] at this
      omega
  · intro x m' ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(refused h2).trans h4, h1, fun _ y => absurd (refused h2) y, by omega⟩

end LeanBoot.Core.Fat

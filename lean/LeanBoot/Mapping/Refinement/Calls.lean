-- SPDX-License-Identifier: MIT
import LeanBoot.Mapping.Refinement.Look
import LeanBoot.Mapping.Refinement.Steps

/-!
# Page mapping: every call does what the specification says

Each theorem follows its call from test to test, beside the specification.
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping
open Mem (word put)

variable {w : UInt64} {m m1 m' : Mem w} {base : Nat} {s s' : State}

theorem zero_iff {x : UInt64} : x = 0 ↔ x.toNat = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.mp h⟩

theorem final_nat {start length : UInt64} (h : length ≠ 0) :
    (final start length < start ↔ 2 ^ 64 < start.toNat + length.toNat) ∧
    (¬ final start length < start →
      (final start length).toNat = start.toNat + length.toNat - 1) := by
  have h := mt zero_iff.mpr h
  have := start.toNat_lt
  have := length.toNat_lt
  unfold final
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod] at *
  omega

/-- The first page after a range. -/
theorem past_nat {f : UInt64} : (f / 4096 + 1).toNat = f.toNat / 4096 + 1 := by
  have := f.toNat_lt
  simp only [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem page_nat {f : UInt64} : (f / 4096).toNat = f.toNat / 4096 := by
  simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]

theorem limit_nat {f : UInt64} : (134217728 < f ↔ limit < f.toNat) ∧
    (f ≤ 134217728 ↔ f.toNat ≤ limit) := ⟨UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le⟩

theorem Tables.enough {l : List (Nat × Nat)} {n : Nat} {access : Nat → Access}
    (t : Tables m base l n access) : 2048 ≤ w.toNat := by
  have := get_lt t.root
  have := t.fits
  have := room_words w (by omega)
  omega

theorem stage_is (t : Told m base s) : word m 4 = stageNum s.stage := by
  rw [Mem.word_eq]; exact t.stage

theorem stage_iff (t : Told m base s) (x : Stage) : word m 4 = stageNum x ↔ s.stage = x := by
  rw [stage_is t]; exact ⟨stageNum_inj, fun h => by rw [h]⟩

theorem stage_late (t : Told m base s) : 1 < word m 4 ↔ s.stage = .ready ∨ s.stage = .closed := by
  rw [stage_is t]; cases s.stage <;> decide

theorem parts_nat (t : Told m base s) : (word m 6).toNat = s.layout.first ∧
    (word m 7).toNat = s.layout.constants ∧ (word m 8).toNat = s.layout.data ∧
    (word m 9).toNat = s.layout.guard ∧ (word m 10).toNat = s.layout.stack ∧
    (word m 11).toNat = s.layout.last := by
  simp only [Mem.word_eq, t.parts]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem meets_data (a : Access) : a.meets .data = decide (a = .data) := by cases a <;> rfl

/-! ## RAM -/

theorem ram_did (i : Inv m base s) (q : Safe s) (start length : UInt64) :
    Did m (ram w start length m) base s (step (room w) s (.ram start.toNat length.toNat))
      131256 := by
  unfold ram step
  have r := begin_ready i
  have z := begin_zero (m := m)
  dsimp only
  generalize begin m = m0 at r z ⊢
  by_cases l0 : length = 0
  · rw [ite_eq_left l0, ite_eq_left (zero_iff.mp l0)]
    exact (did_same (a := .done) i r z).le (Nat.zero_le _)
  rw [ite_eq_right l0, ite_eq_right (mt zero_iff.mpr l0)]
  obtain ⟨wr, fn⟩ := final_nat (start := start) l0
  by_cases o : final start length < start
  · rw [ite_eq_left o, ite_eq_left (wr.mp o)]
    exact (did_refuse i r .range).le (Nat.zero_le _)
  rw [ite_eq_right o, ite_eq_right (mt wr.mpr o)]
  replace fn := fn o
  generalize final start length = f at fn ⊢
  have len := mt zero_iff.mpr l0
  have c : (word m0 5).toNat = s.ram.length := by rw [Mem.word_eq]; exact r.told.count
  generalize word m0 5 = n at c ⊢
  have hw := i.tables.enough
  have lt := w.toNat_lt
  by_cases full : s.ram.length < 256
  · have hn : n.toNat < 256 := by omega
    rw [dite_eq_left ⟨UInt64.le_iff_toNat_le.mpr hw, UInt64.lt_iff_toNat_lt.mpr hn⟩,
      ite_eq_right (show ¬ ranges ≤ s.ram.length by unfold ranges; omega)]
    obtain ⟨a1, a2⟩ := ram_nat (j := n) hn
    have n1 : (n + 1).toNat = n.toNat + 1 := succ_nat hn (by decide)
    generalize e2 : keep m0 n _ _ _ = m2
    have rd : ∀ j, m2.read j = if j = 5 then n + 1 else if j = 1024 + 2 * n.toNat + 1 then
        f / 4096 + 1 else if j = 1024 + 2 * n.toNat then start / 4096 else m0.read j := by
      intro j
      rw [← e2, keep, Mem.read_put, Mem.read_set, Mem.read_set, a1, a2]; rfl
    have rk : ∀ j, j ≠ 5 → j < 1024 + 2 * n.toNat ∨ 1536 ≤ j → m2.read j = m0.read j :=
      fun j h h' => by rw [rd, ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega)]
    have r5 : m2.read 5 = n + 1 := (rd 5).trans (ite_eq_left rfl)
    have r6 : m2.read (1024 + 2 * n.toNat) = start / 4096 := by
      rw [rd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have r7 : m2.read (1024 + 2 * n.toNat + 1) = f / 4096 + 1 := by
      rw [rd, ite_eq_right (by omega), ite_eq_left rfl]
    have r2 : Ready m m2 base s
        { s with ram := s.ram ++ [touched start.toNat length.toNat] } 0 := {
      told := {
        place := by
          rw [rk 1 (by decide) (by omega)]; exact r.told.place
        stage := by
          rw [rk 4 (by decide) (by omega)]; exact r.told.stage
        count := by
          rw [r5, n1, c]; simp
        fits := by simp only [List.length_append, List.length_singleton]; omega
        ram := fun j x h => by
          unfold ramOf
          rcases Nat.lt_or_ge j s.ram.length with g | g
          · rw [List.getElem?_append_left g] at h
            rw [rk _ (by omega) (by omega), rk _ (by omega) (by omega)]
            exact r.told.ram j x h
          · have := get_lt h
            simp only [List.length_append, List.length_singleton] at this
            have e : j = s.ram.length := by omega
            subst e
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h
            rw [← c, r6, r7, past_nat, page_nat, fn]
            exact Option.some.inj h
        parts := by
          rw [rk 6 (by decide) (by omega), rk 7 (by decide) (by omega), rk 8 (by decide) (by omega),
            rk 9 (by decide) (by omega), rk 10 (by decide) (by omega), rk 11 (by decide) (by omega)]
          exact r.told.parts }
      regions := rfl
      access := rfl
      stage := ⟨id, rfl⟩
      words := fun j h => by
        rw [rk j (by omega) (by omega)]; exact r.words j h
      old := by rw [rk 3 (by decide) (by omega)]; exact r.old
      rounds := by rw [← e2]; exact r.rounds }
    have z2 : m2.read 0 = 0 := by
      rw [rk 0 (by decide) (by omega)]; exact z
    clear e2 rd rk r5 r6 r7
    have st : word m2 4 = 0 ↔ s.stage = .telling := stage_iff r2.told .telling
    by_cases t : s.stage = .telling
    · rw [ite_eq_left (st.mpr t), ite_eq_right (show ¬ s.stage ≠ .telling from fun h => h t)]
      have lo : (start / 4096 + if start % 4096 = 0 then 0 else 1).toNat =
          (inside start.toNat length.toNat).1 := by
        have := start.toNat_lt
        unfold inside
        split <;> rename_i h <;>
          simp only [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_mod,
            UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h ⊢ <;> omega
      have hi : (f / 4096 + if f % 4096 = 4095 then 1 else 0).toNat =
          (inside start.toNat length.toNat).2 := by
        have := f.toNat_lt
        unfold inside
        split <;> rename_i h <;>
          simp only [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_mod,
            UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h ⊢ <;> omega
      generalize (start / 4096 + if start % 4096 = 0 then 0 else 1) = a at lo ⊢
      generalize (f / 4096 + if f % 4096 = 4095 then 1 else 0) = b at hi ⊢
      by_cases y : limit < (inside start.toNat length.toNat).2
      · rw [ite_eq_left (limit_nat.1.mpr (by omega)), ite_eq_left y]
        exact (did_refuse i r2 .range).le (Nat.zero_le _)
      · rw [ite_eq_right (mt limit_nat.1.mp (by omega)), ite_eq_right y, ← lo, ← hi]
        refine (change_did i r2 z2 (fun _ => ?_) .data (by unfold limit at y; omega)
          fun p _ _ => .inr (.inr ⟨fun h => absurd h (q.quiet (.inl t) p), nofun⟩)).le (by omega)
        exact r2.find i (.inl (by dsimp only; rw [t]; decide))
    · rw [ite_eq_right (mt st.mp t), ite_eq_left t]
      exact (did_refuse i r2 .order).le (Nat.zero_le _)
  · rw [dite_eq_right (fun h => by have := UInt64.lt_iff_toNat_lt.mp h.2; rw [c] at this; exact full this),
      ite_eq_left (show ranges ≤ s.ram.length by unfold ranges; omega)]
    have r2 : Ready m (put m0 4 3) base s { s with stage := .closed } 0 := {
      told := {
        place := by rw [Mem.read_put]; exact r.told.place
        stage := by rw [Mem.read_put]; rfl
        count := by rw [Mem.read_put]; exact r.told.count
        fits := r.told.fits
        ram := fun j x h => by
          unfold ramOf
          rw [Mem.read_put, Mem.read_put, ite_eq_right (by rw [show UInt64.toNat 4 = 4 from rfl]; omega),
            ite_eq_right (by rw [show UInt64.toNat 4 = 4 from rfl]; omega)]
          exact r.told.ram j x h
        parts := by simp only [Mem.read_put]; exact r.told.parts }
      regions := rfl
      access := rfl
      stage := ⟨fun h => absurd rfl h, rfl⟩
      words := fun j h => by
        rw [Mem.read_put, ite_eq_right (by rw [show UInt64.toNat 4 = 4 from rfl]; omega)]
        exact r.words j h
      old := by rw [Mem.read_put]; exact r.old
      rounds := r.rounds }
    exact (did_refuse i r2 .full).le (Nat.zero_le _)

/-! ## What nobody may map -/

theorem hide_did (i : Inv m base s) (start length : UInt64) :
    Did m (hide w start length m) base s (step (room w) s (.hide start.toNat length.toNat))
      131256 := by
  unfold hide step
  have r := begin_ready i
  have z := begin_zero (m := m)
  dsimp only
  generalize begin m = m0 at r z ⊢
  by_cases l0 : length = 0
  · rw [ite_eq_left l0, ite_eq_left (zero_iff.mp l0)]
    exact (did_same (a := .done) i r z).le (Nat.zero_le _)
  rw [ite_eq_right l0, ite_eq_right (mt zero_iff.mpr l0)]
  obtain ⟨wr, fn⟩ := final_nat (start := start) l0
  by_cases o : final start length < start
  · rw [ite_eq_left o, ite_eq_left (wr.mp o)]
    exact (did_refuse i r .range).le (Nat.zero_le _)
  rw [ite_eq_right o, ite_eq_right (mt wr.mpr o)]
  replace fn := fn o
  generalize final start length = f at fn ⊢
  have st := stage_late r.told
  by_cases t : s.stage = .ready ∨ s.stage = .closed
  · rw [ite_eq_left (st.mpr t), ite_eq_left t]
    exact (did_refuse i r .order).le (Nat.zero_le _)
  rw [ite_eq_right (mt st.mp t), ite_eq_right t]
  have four : UInt64.toNat 4 = 4 := rfl
  have r2 : Ready m (put m0 4 1) base s { s with stage := .hiding } 0 := {
    told := {
      place := by rw [Mem.read_put]; exact r.told.place
      stage := by rw [Mem.read_put]; rfl
      count := by rw [Mem.read_put]; exact r.told.count
      fits := r.told.fits
      ram := fun j x h => by
        unfold ramOf
        rw [Mem.read_put, Mem.read_put, ite_eq_right (by rw [four]; omega), ite_eq_right (by rw [four]; omega)]
        exact r.told.ram j x h
      parts := by simp only [Mem.read_put]; exact r.told.parts }
    regions := rfl
    access := rfl
    stage := ⟨fun _ h => t (.inr h), rfl⟩
    words := fun j h => by
      rw [Mem.read_put, ite_eq_right (by rw [four]; omega)]; exact r.words j h
    old := by rw [Mem.read_put]; exact r.old
    rounds := r.rounds }
  have z2 : (put m0 4 1).read 0 = 0 := by rw [Mem.read_put]; exact z
  have hi : (if f / 4096 + 1 ≤ 134217728 then f / 4096 + 1 else 134217728).toNat =
      min (touched start.toNat length.toNat).2 limit := by
    have p := past_nat (f := f)
    have l := (limit_nat (f := f / 4096 + 1)).2
    unfold touched
    rw [← fn]
    dsimp only
    by_cases y : f / 4096 + 1 ≤ 134217728
    · rw [ite_eq_left y]; have := l.mp y; omega
    · rw [ite_eq_right y]; have := mt l.mpr y; show limit = _; omega
  have lo : (start / 4096).toNat = (touched start.toNat length.toNat).1 := page_nat
  rw [← hi, ← lo]
  refine (change_did i r2 z2 (fun _ => r2.find i (.inl (show Stage.hiding ≠ .closed by decide))) .nothing ?_
    fun p _ _ => .inr (.inl rfl)).le (by omega)
  rw [hi]; exact Nat.min_le_right _ _

/-! ## Devices -/

theorem overlap (t : Told m base s) (a b : UInt64) :
    (a < word m 11 && word m 6 < b) =
      meet (a.toNat, b.toNat) (s.layout.first, s.layout.last) := by
  obtain ⟨h6, -, -, -, -, h11⟩ := parts_nat t
  unfold meet
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, h6, h11]

theorem fit_did {n : Nat} (i : Inv m base s) (r : Ready m m1 base s s n) (z : m1.read 0 = 0)
    (start length least align : UInt64) :
    Ready m (fit m1 start length least align) base s s (n + 256) ∧
      (fit m1 start length least align).read 0 =
        answerNum (s.fit start.toNat length.toNat least.toNat align.toNat) := by
  have no : ∀ a, Ready m (put m1 0 (answerNum a)) base s s (n + 256) ∧
      (put m1 0 (answerNum a)).read 0 = answerNum a := fun a =>
    ⟨(r.answer _).le (by omega), by rw [Mem.read_put]; exact ite_eq_left rfl⟩
  unfold fit State.fit
  dsimp only
  by_cases l0 : length = 0
  · rw [ite_eq_left l0, ite_eq_left (.inl (zero_iff.mp l0))]; exact no .unfit
  rw [ite_eq_right l0]
  by_cases l1 : length < least
  · rw [ite_eq_left l1, ite_eq_left (.inr (.inl (UInt64.lt_iff_toNat_lt.mp l1)))]; exact no .unfit
  rw [ite_eq_right l1]
  have al : start % align = 0 ↔ start.toNat % align.toNat = 0 := by
    rw [zero_iff, UInt64.toNat_mod]
  by_cases l2 : start % align = 0
  rotate_left
  · rw [ite_eq_right l2, ite_eq_left (.inr (.inr (mt al.mpr l2)))]; exact no .unfit
  have fine : ¬ (length.toNat = 0 ∨ length.toNat < least.toNat ∨
      start.toNat % align.toNat ≠ 0) := by
    rintro (h | h | h)
    · exact l0 (zero_iff.mpr h)
    · exact l1 (UInt64.lt_iff_toNat_lt.mpr h)
    · exact h (al.mp l2)
  rw [ite_eq_left l2, ite_eq_right fine]
  obtain ⟨wr, fn⟩ := final_nat (start := start) l0
  by_cases o : final start length < start
  · rw [ite_eq_left o, ite_eq_left (wr.mp o)]; exact no .range
  rw [ite_eq_right o, ite_eq_right (mt wr.mpr o)]
  replace fn := fn o
  generalize final start length = f at fn ⊢
  have e : ((start / 4096).toNat, (f / 4096 + 1).toNat) = touched start.toNat length.toNat := by
    rw [page_nat, past_nat, fn]; rfl
  rw [overlap r.told, e]
  by_cases y : meet (touched start.toNat length.toNat) (s.layout.first, s.layout.last) = true
  · rw [ite_eq_left y, y, Bool.true_or, ite_eq_left rfl]; exact no .inRam
  rw [ite_eq_right y, Bool.eq_false_iff.mpr y, Bool.false_or]
  obtain ⟨k, rn, a⟩ := meets_did (m := m1) i.tables.enough
    (by rw [r.told.count]; exact r.told.fits) (start / 4096) (f / 4096 + 1)
  rw [e, r.told.count] at a
  have r2 := r.more (fun j _ _ h => k j h) rn
  rw [Mem.word_eq, nat14]
  have an : s.ram.any (meet (touched start.toNat length.toNat)) = false ↔
      (meets m1 (start / 4096) (f / 4096 + 1)).read 14 = 0 := by
    rw [a, List.any_eq_false]
    constructor
    · intro h j hj
      have g := List.getElem?_eq_getElem hj
      rw [r.told.ram j _ g]
      exact Bool.eq_false_iff.mpr (h _ (List.getElem_mem hj))
    · intro h x hx
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      have := h j (List.getElem?_eq_some_iff.mp hj).1
      rw [r.told.ram j _ hj] at this
      rw [this]; decide
  by_cases u : (meets m1 (start / 4096) (f / 4096 + 1)).read 14 = 0
  · rw [ite_eq_left u, an.mpr u, ite_eq_right (by decide)]
    exact ⟨r2, (k 0 (by decide)).trans z⟩
  · rw [ite_eq_right u, Bool.eq_true_of_ne_false (mt an.mp u), ite_eq_left rfl]
    exact ⟨r2.answer _, by rw [Mem.read_put]; exact ite_eq_left rfl⟩

theorem answer_done {a : Answer} : answerNum a = 0 ↔ a = .done :=
  ⟨fun h => answerNum_inj h, fun h => by rw [h]; rfl⟩

/-- What a question leaves: the same tables, and an answer. -/
structure Asked (m m' : Mem w) (base : Nat) (s : State) (yes : Bool) (most : Nat) : Prop where
  /-- Nothing changed. -/
  ready : Ready m m' base s s most
  /-- The answer is 0 for yes. -/
  status : m'.read 0 = 0 ↔ yes = true

theorem apart_did (i : Inv m base s) (start length least align : UInt64) :
    Asked m (apart w start length least align m) base s
      (s.apart start.toNat length.toNat least.toNat align.toNat) 256 := by
  unfold apart State.apart
  have r := begin_ready i
  have z := begin_zero (m := m)
  dsimp only
  generalize begin m = m0 at r z ⊢
  have st : word m0 4 = 3 ↔ s.stage = .closed := stage_iff r.told .closed
  by_cases t : s.stage = .closed
  · rw [ite_eq_left (st.mpr t)]
    refine ⟨(r.answer _).le (by omega), ?_⟩
    rw [Mem.read_put]
    simp [t]
  · rw [ite_eq_right (mt st.mp t)]
    obtain ⟨a, b⟩ := fit_did i r z start length least align
    refine ⟨a.le (by omega), ?_⟩
    rw [b, answer_done]
    simp [t]

theorem device_did (i : Inv m base s) (q : Safe s) (start length least align : UInt64) :
    Did m (device w start length least align m) base s
      (step (room w) s (.device start.toNat length.toNat least.toNat align.toNat)) 131512 := by
  unfold device step
  have r := begin_ready i
  have z := begin_zero (m := m)
  dsimp only
  generalize begin m = m0 at r z ⊢
  have st : word m0 4 = 2 ↔ s.stage = .ready := stage_iff r.told .ready
  by_cases t : s.stage = .ready
  rotate_left
  · rw [ite_eq_right (mt st.mp t), ite_eq_left t]
    exact (did_refuse i r .order).le (Nat.zero_le _)
  rw [ite_eq_left (st.mpr t), ite_eq_right (show ¬ s.stage ≠ .ready from fun h => h t)]
  obtain ⟨r2, a⟩ := fit_did i r z start length least align
  generalize fit m0 start length least align = m2 at r2 a ⊢
  rw [Mem.word_eq, nat0]
  by_cases d : s.fit start.toNat length.toNat least.toNat align.toNat = .done
  rotate_left
  · rw [ite_eq_right (by rw [a]; exact mt answer_done.mp d), ite_eq_left d]
    exact (did_same i r2 a).le (by omega)
  rw [d] at a
  rw [ite_eq_left (show m2.read 0 = 0 from a),
    ite_eq_right (show ¬ s.fit start.toNat length.toNat least.toNat align.toNat ≠ .done from
      fun h => h d)]
  unfold State.fit at d
  split at d
  · cases d
  next n1 =>
  split at d
  · cases d
  next n2 =>
  split at d
  · cases d
  next n3 =>
  have l0 : length ≠ 0 := fun h => n1 (.inl (zero_iff.mp h))
  obtain ⟨wr, fn⟩ := final_nat (start := start) l0
  replace fn := fn (mt wr.mp n2)
  generalize final start length = f at fn ⊢
  have e1 : (start / 4096).toNat = (touched start.toNat length.toNat).1 := page_nat
  have e2 : (f / 4096 + 1).toNat = (touched start.toNat length.toNat).2 := by
    rw [past_nat, fn]; rfl
  rw [← e2]
  by_cases y : limit < (f / 4096 + 1).toNat
  · rw [ite_eq_left (limit_nat.1.mpr y), ite_eq_left y]
    exact (did_refuse i r2 .range).le (by omega)
  rw [ite_eq_right (mt limit_nat.1.mp y), ite_eq_right y, ← e1]
  refine (change_did i r2 a (fun _ => r2.find i (.inl (by rw [t]; decide))) .device
    (by unfold limit at y; omega) fun p h1 h2 => ?_).le (by omega)
  by_cases v : s.access p = .nothing
  · exact .inl v
  by_cases u : s.access p = .device
  · exact .inr (.inr ⟨fun _ => rfl, fun _ => u⟩)
  obtain ⟨x, hx, x1, x2⟩ := q.known p v u
  refine absurd ?_ n3
  rw [Bool.or_eq_true, List.any_eq_true]
  refine .inr ⟨x, hx, ?_⟩
  unfold meet
  rw [← e1, ← e2, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

/-! ## Programs -/

theorem suits_every {n : Nat} (i : Inv m base s) (r : Ready m m1 base s s n) {first last : UInt64}
    (hl : last.toNat ≤ 2 ^ 27) (need : Need) :
    Ready m (every m1 first last (needNum need)) base s s (n + 126977) ∧
      (every m1 first last (needNum need)).read 0 = m1.read 0 ∧
      ((every m1 first last (needNum need)).read 14 = 0 ↔
        Spec.Mapping.every first.toNat last.toNat (fun p => (s.access p).meets need) = false) := by
  obtain ⟨a, b, c⟩ := every_did (r.tables i) (r.find i).many i.good.shaped i.good.even
    (Nat.le_refl _) (first := first) hl need
  exact ⟨r.more a b, a 0 (by decide) (by decide) (by decide), c⟩

theorem usable_did (i : Inv m base s) (start length : UInt64) (need : Need) :
    Asked m (usable w start length (needNum need) m) base s
      (s.usable start.toNat length.toNat need) 126977 := by
  unfold usable State.usable
  have r := begin_ready i
  have z := begin_zero (m := m)
  dsimp only
  generalize begin m = m0 at r z ⊢
  have no : (put m0 0 8).read 0 ≠ 0 := by rw [Mem.read_put]; exact (by decide : (8 : UInt64) ≠ 0)
  by_cases l0 : length = 0
  · rw [ite_eq_left l0]
    refine ⟨r.le (Nat.zero_le _), ?_⟩
    simp [z, zero_iff.mp l0]
  rw [ite_eq_right l0]
  have len := mt zero_iff.mpr l0
  obtain ⟨wr, fn⟩ := final_nat (start := start) l0
  by_cases o : final start length < start
  · have := wr.mp o
    rw [ite_eq_left (by simp [o])]
    refine ⟨(r.answer _).le (Nat.zero_le _), ⟨fun h => absurd h no, fun h => ?_⟩⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega
  have o' := mt wr.mpr o
  replace fn := fn o
  generalize final start length = f at fn o ⊢
  have e1 : (start / 4096).toNat = (touched start.toNat length.toNat).1 := page_nat
  have e2 : (f / 4096 + 1).toNat = (touched start.toNat length.toNat).2 := by
    rw [past_nat, fn]; rfl
  rw [← e2, ← e1]
  by_cases y : limit < (f / 4096 + 1).toNat
  · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact .inr (limit_nat.1.mpr y))]
    refine ⟨(r.answer _).le (Nat.zero_le _), ⟨fun h => absurd h no, fun h => ?_⟩⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega
  rw [ite_eq_right (by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact fun h => h.elim o (mt limit_nat.1.mp y))]
  obtain ⟨r2, k, a⟩ := suits_every i r (first := start / 4096) (last := f / 4096 + 1)
    (by unfold limit at y; omega) need
  rw [Mem.word_eq, nat14]
  by_cases u : (every m0 (start / 4096) (f / 4096 + 1) (needNum need)).read 14 = 0
  · rw [ite_eq_left u, a.mp u]
    exact ⟨(r2.answer _).le (by omega), by rw [Mem.read_put]; simp [len]⟩
  · rw [ite_eq_right u, Bool.eq_true_of_ne_false (mt a.mpr u)]
    refine ⟨r2.le (by omega), by
      have := past_nat (f := f)
      have := f.toNat_lt
      rw [k, z]; simp; omega⟩

theorem programs_did (i : Inv m base s) (start pages : UInt64) :
    let a : Answer := if s.stage ≠ .ready then .order
      else if !s.programs start.toNat pages.toNat then .range else .done
    Ready m (programs (begin m) start pages) base s s 126977 ∧
      (programs (begin m) start pages).read 0 = answerNum a ∧
      (a = .done → (start / 4096 + pages).toNat = start.toNat / 4096 + pages.toNat ∧
        start.toNat / 4096 + pages.toNat ≤ 2 ^ 27) := by
  intro a
  have r := begin_ready i
  have z := begin_zero (m := m)
  generalize begin m = m0 at r z ⊢
  have no : ∀ a, Ready m (put m0 0 (answerNum a)) base s s 126977 ∧
      (put m0 0 (answerNum a)).read 0 = answerNum a := fun a =>
    ⟨(r.answer _).le (Nat.zero_le _), by rw [Mem.read_put]; exact ite_eq_left rfl⟩
  unfold programs
  dsimp only
  have st : word m0 4 = 2 ↔ s.stage = .ready := stage_iff r.told .ready
  by_cases t : s.stage = .ready
  rotate_left
  · have ha : a = .order := ite_eq_left t
    rw [ite_eq_right (mt st.mp t), ha]
    exact ⟨(no .order).1, (no .order).2, nofun⟩
  have ha : a = if !s.programs start.toNat pages.toNat then .range else .done :=
    ite_eq_right (fun h => h t)
  rw [ite_eq_left (st.mpr t), ha]
  clear ha a
  have pt := pages.toNat_lt
  have pn : pages ≤ 134217728 → (start / 4096 + pages).toNat = start.toNat / 4096 + pages.toNat := by
    intro h
    have h := UInt64.le_iff_toNat_le.mp h
    have := start.toNat_lt
    simp only [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod] at h ⊢
    omega
  have al : start % 4096 = 0 ↔ start.toNat % 4096 = 0 := by
    rw [zero_iff, UInt64.toNat_mod]; rfl
  by_cases c : (start % 4096 = 0 && pages != 0 && pages ≤ 134217728 &&
      start / 4096 + pages ≤ 134217728 &&
      !(start / 4096 < word m0 11 && word m0 6 < start / 4096 + pages)) = true
  · rw [ite_eq_left c]
    rw [overlap r.told] at c
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at c
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := c
    have e := pn c3
    have li := limit_nat.2.mp c4
    rw [e] at li c5
    rw [page_nat] at c5
    obtain ⟨r2, k, b⟩ := suits_every i r (first := start / 4096) (last := start / 4096 + pages)
      (by unfold limit at li; omega) .read
    rw [Mem.word_eq, nat14]
    rw [e, page_nat] at b
    have pr : s.programs start.toNat pages.toNat =
        Spec.Mapping.every (start.toNat / 4096) (start.toNat / 4096 + pages.toNat)
          (fun p => (s.access p).meets .read) := by
      unfold State.programs
      dsimp only
      simp [al.mp c1, mt zero_iff.mpr c2, li, Bool.eq_false_iff.mpr (by simpa using c5)]
    rw [pr]
    by_cases u : (every m0 (start / 4096) (start / 4096 + pages) (needNum .read)).read 14 = 0
    · rw [ite_eq_left (show (every m0 _ _ 0).read 14 = 0 from u), b.mp u]
      exact ⟨(r2.answer _).le (by omega), by rw [Mem.read_put]; exact ite_eq_left rfl, nofun⟩
    · rw [ite_eq_right (show ¬ (every m0 _ _ 0).read 14 = 0 from u),
        Bool.eq_true_of_ne_false (mt b.mpr u)]
      exact ⟨r2.le (by omega), by exact k.trans z, fun _ => ⟨e, li⟩⟩
  · rw [ite_eq_right c]
    have pr : s.programs start.toNat pages.toNat = false := by
      rw [Bool.eq_false_iff]
      intro h
      apply c
      unfold State.programs at h
      dsimp only at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
      have p1 : pages ≤ 134217728 := UInt64.le_iff_toNat_le.mpr (by
        unfold limit at h3; show pages.toNat ≤ 134217728; omega)
      have e := pn p1
      rw [overlap r.told, e, page_nat]
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
      exact ⟨⟨⟨⟨al.mpr h1, mt zero_iff.mp h2⟩, p1⟩, limit_nat.2.mpr (by omega)⟩, h4⟩
    rw [pr]
    exact ⟨(no .range).1, (no .range).2, nofun⟩

theorem divide_did (i : Inv m base s) (start pages : UInt64) :
    Did m (divide w start pages m) base s (step (room w) s (.divide start.toNat pages.toNat))
      131009 := by
  obtain ⟨r, a, b⟩ := programs_did i start pages
  unfold divide step
  dsimp only at a b ⊢
  generalize programs (begin m) start pages = m0 at r a ⊢
  rw [Mem.word_eq, nat0]
  by_cases t : s.stage = .ready
  rotate_left
  · rw [ite_eq_left t] at a ⊢
    rw [ite_eq_right (by rw [a]; decide)]
    exact (did_same i r a).le (by omega)
  rw [ite_eq_right (show ¬ s.stage ≠ .ready from fun h => h t)] at a b ⊢
  by_cases p : (!s.programs start.toNat pages.toNat) = true
  · rw [ite_eq_left p] at a ⊢
    rw [ite_eq_right (show ¬ m0.read 0 = 0 by rw [a]; decide)]
    exact (did_same i r a).le (by omega)
  rw [ite_eq_right p] at a b ⊢
  rw [ite_eq_left (show m0.read 0 = 0 from a)]
  obtain ⟨e, li⟩ := b rfl
  obtain ⟨d, -, -, -, -⟩ := cut_step i r a (r.find i (.inl (by rw [t]; decide)))
    (edges := [start / 4096, start / 4096 + pages]) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [page_nat]; omega
      · rw [e]; exact li)
  simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, page_nat, e] at d
  exact d.le (Nat.add_le_add_left (show 2016 * 2 ≤ 4032 by decide) 126977)

theorem permit_did (i : Inv m base s) (start pages : UInt64) (use : Use) :
    Did m (permit w start pages (num (access use)) m) base s
      (step (room w) s (.permit start.toNat pages.toNat use)) 258233 := by
  obtain ⟨r, a, b⟩ := programs_did i start pages
  unfold permit step
  dsimp only at a b ⊢
  generalize programs (begin m) start pages = m0 at r a ⊢
  rw [Mem.word_eq, nat0]
  by_cases t : s.stage = .ready
  rotate_left
  · rw [ite_eq_left t] at a ⊢
    rw [ite_eq_right (by rw [a]; decide)]
    exact (did_same i r a).le (by omega)
  rw [ite_eq_right (show ¬ s.stage ≠ .ready from fun h => h t)] at a b ⊢
  by_cases p : (!s.programs start.toNat pages.toNat) = true
  · rw [ite_eq_left p] at a ⊢
    rw [ite_eq_right (show ¬ m0.read 0 = 0 by rw [a]; decide)]
    exact (did_same i r a).le (by omega)
  rw [ite_eq_right p] at a b ⊢
  rw [ite_eq_left (show m0.read 0 = 0 from a), ite_eq_right (by cases use <;> decide)]
  obtain ⟨e, li⟩ := b rfl
  rw [← e, ← page_nat]
  refine change_did i r a (fun _ => r.find i (.inl (by rw [t]; decide))) (access use)
    (by rw [e]; exact li) fun q h1 h2 => ?_
  rw [page_nat] at h1
  rw [e] at h2
  have p := Bool.eq_false_iff.mpr p
  rw [Bool.not_eq_false'] at p
  unfold State.programs at p
  simp only [Bool.and_eq_true] at p
  have := every_iff.mp p.2 q h1 h2
  refine .inr (.inr ⟨fun h => ?_, fun h => by cases use <;> cases h⟩)
  rw [h] at this; cases this

/-! ## The firmware -/

theorem settle_did {n : Nat} (i : Inv m base s) (r : Ready m m1 base s s n) (z : m1.read 0 = 0)
    (t : s.stage ≠ .closed)
    (mem : ∀ p, s.layout.first ≤ p → p < s.layout.last → s.access p = .data) :
    let l := s.layout
    let x := cuts (room w) s.regions [l.first, l.constants, l.data, l.guard, l.stack, l.last]
    Did m (settle m1) base s
      (if x.2 then ({ (((({ s with regions := x.1 } : State).fill l.first l.constants .code).fill
          l.constants l.data .constants).fill l.guard l.stack .nothing) with stage := .ready }, .done)
        else ({ s with regions := x.1 }, .full)) (n + 393768) := by
  obtain ⟨h6, h7, h8, h9, h10, h11⟩ := parts_nat r.told
  have good := i.good.layout t
  unfold settle
  dsimp only
  generalize word m1 6 = a6 at *
  generalize word m1 7 = a7 at *
  generalize word m1 8 = a8 at *
  generalize word m1 9 = a9 at *
  generalize word m1 10 = a10 at *
  generalize word m1 11 = a11 at *
  unfold Layout.good limit at good
  simp only [Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := good
  rw [← h6, ← h11] at mem
  rw [← h6, ← h7, ← h8, ← h9, ← h10, ← h11] at *
  obtain ⟨d, pre, -, pl, c⟩ := cut_step i r z (r.find i (.inl t))
    (edges := [a6, a7, a8, a9, a10, a11]) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil] at d pre pl c
  generalize cut (cut (cut (cut (cut (cut m1 a6) a7) a8) a9) a10) a11 = m2 at d pl ⊢
  have st := d.status
  rw [Mem.word_eq, nat0]
  replace d : Did m m2 base s _ (n + 12096) := d
  by_cases y : (cuts (room w) s.regions [a6.toNat, a7.toNat, a8.toNat, a9.toNat, a10.toNat,
      a11.toNat]).2 = true
  · rw [ite_eq_left y] at st d
    rw [ite_eq_left (show m2.read 0 = 0 from st), ite_eq_left y]
    have c := c y
    have to : ∀ a : Access, a ≠ .device → ∀ p, a6.toNat ≤ p → p < a11.toNat → Mild (s.access p) a :=
      fun a h p h1 h2 => .inr (.inr ⟨fun e => (by rw [mem p h1 h2] at e; cases e),
        fun e => absurd e h⟩)
    obtain ⟨d, pl⟩ := fill_step d pl pre (first := a6) (last := a7) .code (by omega) (c _ (by simp))
      (c _ (by simp)) fun p h1 h2 => to .code nofun p h1 (by omega)
    obtain ⟨d, pl⟩ := fill_step d pl pre (first := a7) (last := a8) .constants (by omega)
      (c _ (by simp)) (c _ (by simp)) fun p h1 h2 => to .constants nofun p (by omega) (by omega)
    obtain ⟨d, pl⟩ := fill_step d pl pre (first := a9) (last := a10) .nothing (by omega)
      (c _ (by simp)) (c _ (by simp)) fun p h1 h2 => .inr (.inl rfl)
    have four : UInt64.toNat 4 = 4 := rfl
    refine Did.le (n := n + 12096 + 127224 + 127224 + 127224) ?_ (by omega)
    change Did m (fill (fill (fill m2 a6 a7 2) a7 a8 3) a9 a10 0) _ _ _ _ at d
    generalize fill (fill (fill m2 a6 a7 2) a7 a8 3) a9 a10 0 = m3 at d ⊢
    have rk : ∀ j, j ≠ 4 → (put m3 4 2).read j = m3.read j := fun j h => by
      rw [Mem.read_put]; exact ite_eq_right (by rw [four]; exact h)
    have pl' : Placed (put m3 4 2) base := ⟨(congrArg _ (rk 1 (by decide))).trans d.told.place,
      pl.even, pl.low⟩
    exact {
      told := {
        place := pl'.told
        stage := by rw [Mem.read_put]; exact ite_eq_left four.symm
        count := by rw [rk 5 (by decide)]; exact d.told.count
        fits := d.told.fits
        ram := fun j x h => by
          unfold ramOf
          rw [rk _ (by omega), rk _ (by omega)]
          exact d.told.ram j x h
        parts := by
          rw [rk 6 (by decide), rk 7 (by decide), rk 8 (by decide), rk 9 (by decide),
            rk 10 (by decide), rk 11 (by decide)]
          exact d.told.parts }
      good := ⟨d.good.shaped, d.good.even, d.good.high, fun _ => i.good.layout t⟩
      tables := d.tables.same fun j h => rk j (by omega)
      find := fun _ => pl'
      status := (rk 0 (by decide)).trans d.status
      old := (congrArg _ (rk 3 (by decide))).trans d.old
      more := d.more
      cells := fun t r h j hj => by
        have e : cellAt (put m3 4 2) t j = cellAt m3 t j := rk _ (by omega)
        rw [e]; exact d.cells t r h j hj
      rounds := d.rounds }
  · rw [ite_eq_right y] at st d
    rw [ite_eq_right (by rw [st]; exact (by decide : ¬ (3 : UInt64) = 0)), ite_eq_right y]
    exact d.le (by omega)

theorem place_did (i : Inv m base s) (start length : UInt64) :
    Did m (place w start length m) base s (step (room w) s (.place start.toNat length.toNat))
      647722 := by
  unfold place step State.place
  have r := begin_ready i
  have z := begin_zero (m := m)
  dsimp only
  generalize begin m = m0 at r z ⊢
  have st := stage_late r.told
  by_cases t : s.stage = .ready ∨ s.stage = .closed
  · rw [ite_eq_left (st.mpr t), ite_eq_left t]
    exact (did_refuse i r .order).le (Nat.zero_le _)
  rw [ite_eq_right (mt st.mp t), ite_eq_right t]
  have t' : s.stage ≠ .closed := fun h => t (.inr h)
  have good := i.good.layout t'
  unfold Layout.good limit at good
  simp only [Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨h6, -, -, -, -, h11⟩ := parts_nat r.told
  obtain ⟨r1, k1, a1⟩ := suits_every i r (first := word m0 6) (last := word m0 11)
    (by rw [h11]; exact good.2) .data
  rw [h6, h11] at a1
  simp only [meets_data] at a1
  change Ready m (every m0 (word m0 6) (word m0 11) 3) _ _ _ _ at r1
  change (every m0 (word m0 6) (word m0 11) 3).read 0 = _ at k1
  change (every m0 (word m0 6) (word m0 11) 3).read 14 = 0 ↔ _ at a1
  generalize every m0 (word m0 6) (word m0 11) 3 = m1 at r1 k1 a1 ⊢
  simp only [Mem.word_eq (m := m1) (i := 14), nat14]
  by_cases u : m1.read 14 = 0
  · rw [ite_eq_left u, a1.mp u, ite_eq_left (by rfl)]
    exact (did_refuse i r1 .firmware).le (by omega)
  have mem := Bool.eq_true_of_ne_false (mt a1.mpr u)
  rw [ite_eq_right u, mem, Bool.not_true, ite_eq_right Bool.false_ne_true]
  by_cases l0 : length = 0
  · rw [ite_eq_left (by simp [l0]), ite_eq_left (.inl (zero_iff.mp l0))]
    exact (did_refuse i r1 .tree).le (by omega)
  obtain ⟨wr, fn⟩ := final_nat (start := start) l0
  by_cases o : final start length < start
  · rw [ite_eq_left (by simp [o]), ite_eq_left (.inr (.inl (wr.mp o)))]
    exact (did_refuse i r1 .tree).le (by omega)
  replace fn := fn o
  have o' := mt wr.mpr o
  generalize final start length = f at fn o ⊢
  have e1 : (start / 4096).toNat = (touched start.toNat length.toNat).1 := page_nat
  have e2 : (f / 4096 + 1).toNat = (touched start.toNat length.toNat).2 := by
    rw [past_nat, fn]; rfl
  by_cases y : limit < (f / 4096 + 1).toNat
  · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact .inr (limit_nat.1.mpr y)),
      ite_eq_left (.inr (.inr (by rw [← e2]; exact y)))]
    exact (did_refuse i r1 .tree).le (by omega)
  have no : ¬ (length.toNat = 0 ∨ 2 ^ 64 < start.toNat + length.toNat ∨
      limit < (touched start.toNat length.toNat).2) := by
    rintro (h | h | h)
    · exact l0 (zero_iff.mpr h)
    · exact o' h
    · exact y (by rw [e2]; exact h)
  rw [ite_eq_right no, ite_eq_right (by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact fun h => h.elim (fun h => h.elim l0 o) (mt limit_nat.1.mp y)), overlap r1.told, e1, e2]
  by_cases v : meet (touched start.toNat length.toNat) (s.layout.first, s.layout.last) = true
  · rw [ite_eq_left v, ite_eq_left (by rw [v]; rfl)]
    exact (did_refuse i r1 .tree).le (by omega)
  rw [ite_eq_right v]
  obtain ⟨r2, k2, a2⟩ := suits_every i r1 (first := start / 4096) (last := f / 4096 + 1)
    (by unfold limit at y; omega) .data
  rw [e1, e2] at a2
  simp only [meets_data] at a2
  change Ready m (every m1 (start / 4096) (f / 4096 + 1) 3) _ _ _ _ at r2
  change (every m1 (start / 4096) (f / 4096 + 1) 3).read 0 = _ at k2
  change (every m1 (start / 4096) (f / 4096 + 1) 3).read 14 = 0 ↔ _ at a2
  generalize every m1 (start / 4096) (f / 4096 + 1) 3 = m2 at r2 k2 a2 ⊢
  rw [Mem.word_eq, nat14]
  by_cases u : m2.read 14 = 0
  · rw [ite_eq_left u, ite_eq_left (by rw [a2.mp u, Bool.or_eq_true]; exact .inr rfl)]
    exact (did_refuse i r2 .tree).le (by omega)
  rw [ite_eq_right u, ite_eq_right (by
    rw [Bool.eq_true_of_ne_false (mt a2.mpr u), Bool.eq_false_iff.mpr v]; decide)]
  refine (settle_did i r2 (k2.trans (k1.trans z)) t' fun p h1 h2 => ?_).le (by omega)
  exact of_decide_eq_true (every_iff.mp mem p h1 h2)

end LeanBoot.Core.Mapping

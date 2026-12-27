-- SPDX-License-Identifier: MIT
import LeanBoot.MemoryMap.Impl
import LeanBoot.MemoryMap.Refinement.Runs
import LeanBoot.MemoryMap.Refinement.Words

/-!
# Memory map: the three loops

Searching the map, making room in it, and joining runs: each loop of the core does what
the function of the specification does, in at most one round for each run.
-/

namespace LeanBoot.Core.MemoryMap

open LeanBoot.MemoryMap LeanBoot.Spec.MemoryMap
open Mem (word put)
open Rows

variable {w : UInt64} {m : Mem w} {s : State}

theorem pred_toNat {x : UInt64} {k : Nat} (h : x.toNat = k + 1) : (x - 1).toNat = k := by
  have := x.toNat_lt
  simp only [UInt64.toNat_sub, UInt64.toNat_one]; omega

/-! ## Searching -/

/-- What a search leaves: only word 5 has changed, and it has the place of what was found. -/
structure Searched (m m' : Mem w) (rs : List Run) (found : Option (Nat × Run)) : Prop where
  /-- Every other word is as it was. -/
  keeps : ∀ j, j ≠ 5 → m'.read j = m.read j
  /-- One round for each run at most. -/
  rounds : m'.rounds ≤ m.rounds + rs.length
  /-- Nothing was found, or the run at this place. -/
  found : match found with
    | none => m'.read 5 = 0
    | some (i, r) => (m'.read 5).toNat = i + 1 ∧ ∃ h : i < rs.length, rs[i] = r

theorem Searched.holds {m' : Mem w} {rs : List Run} {f : Option (Nat × Run)}
    (h : Searched m m' rs f) (hh : Holds m s) : Holds m' s where
  count := by rw [h.keeps 2 (by decide)]; exact hh.count
  key := by rw [h.keeps 3 (by decide)]; exact hh.key
  ended := by rw [h.keeps 4 (by decide)]; exact hh.ended
  lays j hj k hk := by rw [h.keeps _ (by omega)]; exact hh.lays j hj k hk

/-- The core's test of a run's words is the specification's test of the run. -/
def Tests (rs : List Run) (good : UInt64 → UInt64 → UInt64 → UInt64 → Bool)
    (good' : Run → Bool) : Prop :=
  ∀ r ∈ rs, ∀ first count tag asked : UInt64, first.toNat = r.first → count.toNat = r.count →
    tag.toNat = field r 2 → asked.toNat = r.asked → good first count tag asked = good' r

theorem last_did (hh : Holds m s) (fits : s.runs.length ≤ room w)
    {good : UInt64 → UInt64 → UInt64 → UInt64 → Bool} {good' : Run → Bool}
    (g : Tests s.runs good good') :
    Searched m (last m good) s.runs (Spec.MemoryMap.last good' s.runs) := by
  have hc := hh.count
  have hl := hh.lays
  generalize s.runs = rs at *
  unfold last
  refine loop_rule (P := fun left x m' => x.toNat = left ∧ left ≤ rs.length ∧
      (∀ j, j ≠ 5 → m'.read j = m.read j) ∧ m'.read 5 = 0 ∧
      m'.rounds + left = m.rounds + rs.length ∧ ∀ r ∈ rs.drop left, good' r = false)
    (Q := fun m' => Searched m m' rs (Spec.MemoryMap.last good' rs)) ?_ ?_ ?_
  · rintro left x m' ⟨hx, le, k, z, r, n⟩
    have hp := pred_toNat hx
    have c : x - 1 < slots w := by rw [slot_lt m, hp]; omega
    have lt : left < rs.length := by omega
    have a : At m'.tick (x - 1).toNat rs[left] := fun j hj => by
      rw [Mem.read_tick, k _ (by omega), hp]
      have := hl left lt j hj
      rwa [Nat.zero_add] at this
    have e := g rs[left] (List.getElem_mem lt) _ _ _ _ (part_eq (k := 0) c (by decide) a)
      (part_eq (k := 1) c (by decide) a) (part_eq (k := 2) c (by decide) a)
      (part_eq (k := 3) c (by decide) a)
    rw [dite_eq_left c, e]
    cases t : good' rs[left]
    case false =>
      refine ⟨hp, by omega, k, z, by simp only [Mem.rounds_tick]; omega, fun r hr => ?_⟩
      rw [List.drop_eq_getElem_cons lt] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact t
      · exact n r hr
    case true =>
      simp only [ite_true]
      have el : rs = rs.take left ++ rs[left] :: rs.drop (left + 1) := by
        rw [← List.drop_eq_getElem_cons lt, List.take_append_drop]
      have f : Spec.MemoryMap.last good' rs = some (left, rs[left]) := by
        have := last_eq (pre := rs.take left) t n
        rw [← el, List.length_take, Nat.min_eq_left (by omega)] at this
        exact this
      rw [f]
      refine ⟨fun j hj => ?_, by simp only [Mem.rounds_put, Mem.rounds_tick]; omega, ?_, lt, rfl⟩
      · rw [Mem.read_put]; exact (ite_eq_right hj).trans (k j hj)
      · simp [hx]
  · rintro x m' ⟨hx, le, k, z, r, n⟩
    have : Spec.MemoryMap.last good' rs = none := by
      cases e : Spec.MemoryMap.last good' rs with
      | none => rfl
      | some y =>
        obtain ⟨pre, post, rfl, -, t, -⟩ := last_some e
        have := n y.2 (by simp); rw [t] at this; cases this
    rw [this]; exact ⟨k, by omega, z⟩
  · refine ⟨by simp, by simp [hc], fun j hj => ?_, by simp, by simp [hc], ?_⟩
    · rw [Mem.read_put]; exact ite_eq_right hj
    · intro r hr; simp [hc] at hr

/-! ## Making room -/

theorem gap_did {pre post : List Run} {i up : UInt64} (hc : (m.read 2).toNat = (pre ++ post).length)
    (hl : Lays m 0 (pre ++ post)) (hi : i.toNat = pre.length) (h0 : 0 < up.toNat)
    (fits : (pre ++ post).length + up.toNat ≤ room w) :
    (∀ j < 32, (gap i up m).read j = m.read j) ∧ Lays (gap i up m) 0 pre ∧
      Lays (gap i up m) (pre.length + up.toNat) post ∧
      (gap i up m).rounds ≤ m.rounds + post.length := by
  have lt := room_lt w
  rw [List.length_append] at hc fits
  unfold gap
  refine loop_rule (P := fun left x m' => x.toNat = pre.length + left ∧ left ≤ post.length ∧
      (∀ j < 32, m'.read j = m.read j) ∧ Lays m' 0 (pre ++ post.take left) ∧
      Lays m' (pre.length + left + up.toNat) (post.drop left) ∧
      m'.rounds + left = m.rounds + post.length)
    (Q := fun m' => (∀ j < 32, m'.read j = m.read j) ∧ Lays m' 0 pre ∧
      Lays m' (pre.length + up.toNat) post ∧ m'.rounds ≤ m.rounds + post.length) ?_ ?_ ?_
  · rintro left x m' ⟨hx, le, k, l1, l2, r⟩
    have hp : (x - 1).toNat = pre.length + left := pred_toNat (by omega)
    have hu : (x - 1 + up).toNat = pre.length + left + up.toNat := by
      rw [UInt64.toNat_add, hp]; omega
    have c1 : x - 1 < slots w := by rw [slot_lt m, hp]; omega
    have c2 : x - 1 + up < slots w := by rw [slot_lt m, hu]; omega
    have lt' : left < post.length := by omega
    rw [List.take_succ_eq_append_getElem lt', ← List.append_assoc, Lays.append, Lays.cons] at l1
    obtain ⟨l0, a, -⟩ := l1
    have a : At m'.tick (x - 1).toNat post[left] := by
      rw [List.length_append, List.length_take, Nat.min_eq_left (by omega), Nat.zero_add] at a
      rw [hp]; exact a
    rw [dite_eq_left ⟨c1, c2⟩]
    refine ⟨hp, by omega, fun j hj => (write_low hj).trans (k j hj), ?_, ?_, ?_⟩
    · refine Lays.write (m := m'.tick) l0 (.inr ?_)
      rw [hu, List.length_append, List.length_take, Nat.min_eq_left (by omega)]; omega
    · rw [List.drop_eq_getElem_cons lt', Lays.cons]
      constructor
      · rw [← hu]
        exact write_at (part_eq (k := 0) c1 (by decide) a) (part_eq (k := 1) c1 (by decide) a)
          (part_eq (k := 2) c1 (by decide) a) (part_eq (k := 3) c1 (by decide) a)
      · refine Lays.write (m := m'.tick) ?_ (.inl (by rw [hu]; omega))
        rwa [show pre.length + left + up.toNat + 1 = pre.length + (left + 1) + up.toNat by omega]
    · simp only [write_rounds, Mem.rounds_tick]; omega
  · rintro x m' ⟨hx, le, k, l1, l2, r⟩
    refine ⟨k, by simpa using l1, by simpa using l2, by omega⟩
  · have e : (word m 2 - i).toNat = post.length := by
      rw [Mem.word_eq]
      have := (m.read 2).toNat_lt
      simp only [UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hc, hi]
      omega
    rw [e]
    refine ⟨by simpa using hc, Nat.le_refl _, fun _ _ => rfl, by simpa using hl, ?_, rfl⟩
    simp [Lays.nil]

/-! ## Joining -/

/-- What the loop that joins leaves: the joined runs, the last of them at word 6. -/
structure Joined (m m' : Mem w) (pre l : List Run) (a : Run) : Prop where
  /-- Of the first words, only word 6 has changed. -/
  keeps : ∀ j < 32, j ≠ 6 → m'.read j = m.read j
  /-- It is the place of the last run. -/
  last : (m'.read 6).toNat + 1 = (pre ++ tidyFrom a l).length
  /-- The runs are joined. -/
  lays : Lays m' 0 (pre ++ tidyFrom a l)
  /-- One round for each run that is read. -/
  rounds : m'.rounds ≤ m.rounds + l.length

theorem joinRuns_did {pre l : List Run} {a : Run} {k : UInt64}
    (hc : (m.read 2).toNat = (pre ++ a :: l).length) (hl : Lays m 0 (pre ++ a :: l))
    (hk : k.toNat = pre.length) (fits : (pre ++ a :: l).length ≤ room w)
    (sound : ∀ r ∈ a :: l, Sound r) : Joined m (joinRuns k m) pre l a := by
  have lt := room_lt w
  rw [List.length_append, List.length_cons] at hc fits
  unfold joinRuns
  -- Runs are joined to `cur`, and `rest` is still to be read.
  refine loop_rule (P := fun left x m' => ∃ done_ cur rest,
      done_ ++ tidyFrom cur rest = tidyFrom a l ∧ rest.length = left ∧
      x.toNat + left = pre.length + (l.length + 1) ∧
      (m'.read 6).toNat = pre.length + done_.length ∧ (m'.read 6).toNat < x.toNat ∧
      (∀ j < 32, j ≠ 6 → m'.read j = m.read j) ∧ Lays m' 0 (pre ++ done_) ∧
      At m' (pre.length + done_.length) cur ∧ Lays m' x.toNat rest ∧
      (∀ r ∈ cur :: rest, Sound r) ∧ m'.rounds + left = m.rounds + l.length)
    (Q := fun m' => Joined m m' pre l a) ?_ ?_ ?_
  · rintro left x m' ⟨done_, cur, rest, e, hr, hx, h6, hlt, keeps, l0, ac, lr, hs, r⟩
    obtain ⟨b, rest, rfl⟩ : ∃ b rest', rest = b :: rest' := by
      cases rest with
      | nil => simp at hr
      | cons b rest => exact ⟨b, rest, rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    rw [Lays.cons] at lr
    obtain ⟨ab, lr⟩ := lr
    have h6' : (m'.tick.word 6).toNat = pre.length + done_.length := by
      rw [Mem.word_eq]; exact h6
    have h61 : (m'.tick.word 6 + 1).toNat = pre.length + done_.length + 1 := by
      rw [UInt64.toNat_add, h6']; simp only [UInt64.toNat_one]; omega
    have hx1 : (x + 1).toNat = x.toNat + 1 := by
      rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; omega
    have c0 : x < slots w := by rw [slot_lt m]; omega
    have c1 : m'.tick.word 6 < slots w := by rw [slot_lt m, h6']; omega
    have c2 : m'.tick.word 6 + 1 < slots w := by rw [slot_lt m, h61]; omega
    have ab : At m'.tick x.toNat b := ab
    have ac' : At m'.tick (m'.tick.word 6).toNat cur := by rw [h6']; exact ac
    have x0 := part_eq (k := 0) c0 (by decide) ab
    have x1 := part_eq (k := 1) c0 (by decide) ab
    have x2 := part_eq (k := 2) c0 (by decide) ab
    have x3 := part_eq (k := 3) c0 (by decide) ab
    have y0 := part_eq (k := 0) c1 (by decide) ac'
    have y1 := part_eq (k := 1) c1 (by decide) ac'
    have y2 := part_eq (k := 2) c1 (by decide) ac'
    have y3 := part_eq (k := 3) c1 (by decide) ac'
    have sc := hs cur (by simp)
    have sb := hs b (by simp)
    have lc := sc.low
    have lb := sb.low
    have small : pageLimit = 4503599627370496 := rfl
    simp only [Run.stop, small] at lc lb
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, field] at x0 x1 x3 y0 y1 y3
    dsimp only
    rw [dite_eq_left ⟨c0, c1, c2⟩]
    have same : (part m'.tick (m'.tick.word 6) 0 c1 + part m'.tick (m'.tick.word 6) 1 c1 =
          part m'.tick x 0 c0 ∧ part m'.tick (m'.tick.word 6) 2 c1 = part m'.tick x 2 c0 ∧
        part m'.tick (m'.tick.word 6) 3 c1 = 0 ∧ part m'.tick x 3 c0 = 0) ↔ joins cur b := by
      have t := tag_inj sc.named sb.named
      simp only [← UInt64.toNat_inj, UInt64.toNat_add, x0, x2, x3, y0, y1, y2, y3,
        UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, joins, Run.stop, t, and_assoc]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [show tidyFrom cur (b :: rest) = if joins cur b then tidyFrom (cur.with b) rest
      else cur :: tidyFrom b rest from rfl] at e
    by_cases j : joins cur b
    · rw [ite_eq_left (same.mpr j)]
      rw [ite_eq_left j] at e
      have sum : (part m'.tick (m'.tick.word 6) 1 c1 + part m'.tick x 1 c0).toNat =
          cur.count + b.count := by rw [UInt64.toNat_add, x1, y1]; omega
      refine ⟨done_, cur.with b, rest, e, hr, by rw [hx1]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [setCount_read, ite_eq_right (by omega)]; exact h6
      · rw [setCount_read, ite_eq_right (by omega), hx1]
        show (m'.read 6).toNat < _; omega
      · intro j hj n; rw [setCount_read, ite_eq_right (by omega)]; exact keeps j hj n
      · refine Lays.setCount (m := m'.tick) l0 (.inr ?_)
        rw [h6', List.length_append]; omega
      · have := setCount_at (h := c1) (v := part m'.tick (m'.tick.word 6) 1 c1 +
          part m'.tick x 1 c0) ac'
        rw [sum, h6'] at this; exact this
      · rw [hx1]
        exact Lays.setCount (m := m'.tick) lr (.inl (by rw [h6']; omega))
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact join_sound j sc sb
        · exact hs r (by simp [hr])
      · show m'.tick.rounds + left = _
        rw [Mem.rounds_tick]; omega
    · rw [ite_eq_right fun x => j (same.mp x)]
      rw [ite_eq_right j] at e
      refine ⟨done_ ++ [cur], b, rest, by simpa using e, hr, by rw [hx1]; omega, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · rw [Mem.read_put]
        refine (congrArg UInt64.toNat (ite_eq_left rfl)).trans ?_
        rw [h61, List.length_append]; rfl
      · rw [Mem.read_put]
        refine Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg UInt64.toNat (ite_eq_left rfl))) ?_
        rw [h61, hx1]; omega
      · intro j hj n
        rw [Mem.read_put]
        exact (ite_eq_right n).trans ((write_low hj).trans (keeps j hj n))
      · refine Lays.put ?_ _ _ _
        rw [← List.append_assoc, Lays.append, Lays.cons]
        refine ⟨Lays.write (m := m'.tick) l0 (.inr ?_), ?_, Lays.nil⟩
        · rw [h61, List.length_append]; omega
        · rw [Nat.zero_add, List.length_append]
          exact write_other (by rw [h61]; omega) ac
      · refine At.put ?_ _ _ _
        rw [List.length_append, List.length_singleton, ← Nat.add_assoc, ← h61]
        exact write_at x0 x1 x2 x3
      · refine Lays.put ?_ _ _ _
        rw [hx1]
        exact Lays.write (m := m'.tick) lr (.inl (by rw [h61]; omega))
      · exact fun r hr => hs r (List.mem_cons_of_mem _ hr)
      · simp only [Mem.rounds_put, write_rounds, Mem.rounds_tick]; omega
  · rintro x m' ⟨done_, cur, rest, e, hr, hx, h6, hlt, keeps, l0, ac, lr, hs, r⟩
    cases List.length_eq_zero_iff.mp hr
    rw [tidyFrom] at e
    refine ⟨keeps, ?_, ?_, by omega⟩
    · rw [← e, h6]; simp [Nat.add_assoc]
    · rw [← e, ← List.append_assoc, Lays.append, Lays.cons]
      refine ⟨l0, ?_, Lays.nil⟩
      rw [Nat.zero_add, List.length_append]; exact ac
  · have e : (word m 2 - k - 1).toNat = l.length := by
      rw [Mem.word_eq]
      have := (m.read 2).toNat_lt
      simp only [UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hc, hk]
      omega
    have e1 : (k + 1).toNat = pre.length + 1 := by
      rw [UInt64.toNat_add, hk]; simp only [UInt64.toNat_one]; omega
    rw [Lays.append, Lays.cons] at hl
    obtain ⟨l0, la, ll⟩ := hl
    rw [Nat.zero_add] at la ll
    rw [e]
    rw [e1]
    refine ⟨[], a, l, rfl, rfl, by omega, by simp [hk], by simp [hk], fun j hj n => ?_, ?_,
      la.put _ _ _, ll.put _ _ _, sound, rfl⟩
    · rw [Mem.read_put]; exact ite_eq_right n
    · simpa using l0.put 6 k (by decide)

theorem join_did {pre l : List Run} {a : Run} {k : UInt64}
    (hc : (m.read 2).toNat = (pre ++ a :: l).length) (hl : Lays m 0 (pre ++ a :: l))
    (hk : k.toNat = pre.length) (fits : (pre ++ a :: l).length ≤ room w)
    (sound : ∀ r ∈ a :: l, Sound r) :
    (∀ j < 32, j ≠ 2 → j ≠ 6 → (join k m).read j = m.read j) ∧
      ((join k m).read 2).toNat = (pre ++ tidyFrom a l).length ∧
      Lays (join k m) 0 (pre ++ tidyFrom a l) ∧ (join k m).rounds ≤ m.rounds + l.length := by
  have h := joinRuns_did hc hl hk fits sound
  have lt := room_lt w
  have : (pre ++ tidyFrom a l).length ≤ (pre ++ a :: l).length := by
    have := tidyFrom_length l a
    simp only [List.length_append, List.length_cons]; omega
  unfold join
  refine ⟨fun j hj n2 n6 => ?_, ?_, h.lays.put _ _ _, h.rounds⟩
  · rw [Mem.read_put]; exact (ite_eq_right n2).trans (h.keeps j hj n6)
  · rw [Mem.read_put]
    refine (congrArg UInt64.toNat (ite_eq_left rfl)).trans ?_
    have := h.last
    rw [Mem.word_eq, UInt64.toNat_add]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega

end LeanBoot.Core.MemoryMap

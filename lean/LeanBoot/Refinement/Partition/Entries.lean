-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Partition
import LeanBoot.Refinement.Rows
import LeanBoot.Refinement.Text
import LeanBoot.Spec.Partition

/-!
# Partition tables: one entry after the other

What the words hold after some entries were read, and that each round of the loops reads the
next one as the specification says.
-/

namespace LeanBoot.Core.Partition

open LeanBoot.Spec.Partition (Entry fit list)
open Rows

variable {n w : UInt64}

theorem load_eq (t : Input n) (i : UInt64) (h : i.toNat + 4 ≤ 2 ^ 64) :
    (load t i).toNat = t.view.little i.toNat 4 := word_eq t i h

theorem little_split (b : Bytes) (p : Nat) :
    b.little p 8 = b.little p 4 + b.little (p + 4) 4 * 4294967296 := by
  simp only [Bytes.little, Nat.add_assoc, Nat.reduceAdd]; omega

theorem long_eq (t : Input n) (i : UInt64) (h : i.toNat + 8 ≤ 2 ^ 64) :
    (long t i).toNat = t.view.little i.toNat 8 := by
  have e : (i + 4).toNat = i.toNat + 4 := by simp; omega
  have b0 := little_lt t.view 4 i.toNat
  have b1 := little_lt t.view 4 (i.toNat + 4)
  rw [little_split]
  simp only [long, UInt64.toNat_add, UInt64.toNat_mul, load_eq t i (by omega),
    load_eq t (i + 4) (by omega), e, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- What row `i` says. -/
noncomputable def row (m : Mem w) (i : Nat) : Entry :=
  ⟨⟨(m.read (32 + 4 * i)).toNat, (m.read (32 + 4 * i + 1)).toNat⟩,
    (m.read (32 + 4 * i + 2)).toNat, (m.read (32 + 4 * i + 3)).toNat⟩

/-- What the first rows say. -/
noncomputable def rows (m : Mem w) (count : Nat) : List Entry := (List.range count).map (row m)

theorem rows_succ (m : Mem w) (k : Nat) : rows m (k + 1) = rows m k ++ [row m k] := by
  simp [rows, List.range_succ]

theorem rows_same {m m' : Mem w} {k : Nat} (h : ∀ j, 32 ≤ j → j < 32 + 4 * k →
    m'.read j = m.read j) : rows m' k = rows m k := by
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  unfold row
  rw [h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega),
    h _ (by omega) (by omega)]

/-- What the search for an entry that overlaps leaves in the words. -/
structure Looked (m m' : Mem w) (i : Nat) (fine : Prop) : Prop where
  /-- Only the status can change. -/
  same : ∀ j, j ≠ 0 → m'.read j = m.read j
  /-- It stays, if there is none. -/
  good : fine → m'.read 0 = m.read 0
  /-- Else the table is refused. -/
  bad : ¬ fine → m'.read 0 = 2
  /-- It takes at most one round for each. -/
  rounds : m'.rounds ≤ m.rounds + i

/-- An entry shares no block with a range. -/
def Clear (start stop : Nat) (e : Entry) : Prop :=
  e.span.length = 0 ∨ stop ≤ e.span.start ∨ e.span.start + e.span.length ≤ start

theorem apart_did (m : Mem w) (i start stop : UInt64) (h : i.toNat ≤ room w)
    (small : ∀ j < i.toNat, (row m j).span.start + (row m j).span.length < 2 ^ 64) :
    Looked m (apart i start stop m) i.toNat
      (∀ j < i.toNat, Clear start.toNat stop.toNat (row m j)) := by
  unfold apart
  refine loop_rule
    (P := fun left j m' => j.toNat + left = i.toNat ∧ m'.rounds = m.rounds + j.toNat ∧
      (∀ k, m'.read k = m.read k) ∧ ∀ k < j.toNat, Clear start.toNat stop.toNat (row m k))
    (Q := fun m' => Looked m m' i.toNat
      (∀ j < i.toNat, Clear start.toNat stop.toNat (row m j)))
    ?_ ?_ ⟨by simp, by simp, fun _ => rfl, fun k hk => absurd hk (by simp)⟩
  · intro left j m' ⟨h1, h2, h3, h4⟩
    have hj : j < slots w := by rw [slot_lt m]; omega
    have e : (j + 1).toNat = j.toNat + 1 := by
      have := i.toNat_lt; simp only [UInt64.toNat_add, UInt64.toNat_ofNat]; omega
    have p0 : part m'.tick j 0 hj = m.read (32 + 4 * j.toNat) := by
      rw [part_read hj]; exact h3 _
    have p1 : part m'.tick j 1 hj = m.read (32 + 4 * j.toNat + 1) := by
      rw [part_read hj]; exact h3 _
    have s := small j.toNat (by omega)
    have c : (part m'.tick j 1 hj = 0 ∨ stop ≤ part m'.tick j 0 hj ∨
        part m'.tick j 0 hj + part m'.tick j 1 hj ≤ start) ↔
        Clear start.toNat stop.toNat (row m j.toNat) := by
      rw [p0, p1]
      simp only [row] at s
      simp only [Clear, row, ← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.toNat_add,
        UInt64.toNat_ofNat, Nat.zero_mod]
      rw [Nat.mod_eq_of_lt s]
    dsimp only
    rw [dite_eq_left hj]
    by_cases g : Clear start.toNat stop.toNat (row m j.toNat)
    · rw [ite_eq_left (c.mpr g)]
      refine ⟨by omega, by simp only [Mem.rounds_tick]; omega, h3, fun k hk => ?_⟩
      by_cases ek : k = j.toNat
      · rw [ek]; exact g
      · exact h4 k (by omega)
    · rw [ite_eq_right (mt c.mp g)]
      refine ⟨fun k hk => ?_, fun f => absurd (f _ (by omega)) g, fun _ => by simp, ?_⟩
      · rw [Mem.read_put, ite_eq_right (by simpa using hk)]; exact h3 k
      · simp only [Mem.rounds_put, Mem.rounds_tick]; omega
  · intro j m' ⟨h1, h2, h3, h4⟩
    refine ⟨fun k _ => h3 k, fun _ => h3 0, fun f => absurd ?_ f, by omega⟩
    have : j.toNat = i.toNat := h1
    rwa [this] at h4

/-- What reading one entry leaves in the words. -/
structure Added (m m' : Mem w) (i : Nat) (answer : Option Entry) : Prop where
  /-- What is remembered stays. -/
  same : ∀ j, j ≠ 0 → j < 32 → m'.read j = m.read j
  /-- An accepted entry is in its row, after those before it. -/
  good : ∀ e, answer = some e → m'.read 0 = 0 ∧ rows m' (i + 1) = rows m i ++ [e]
  /-- Else the table is refused. -/
  bad : answer = none → m'.read 0 = 2
  /-- It looks at each entry before it once. -/
  rounds : m'.rounds ≤ m.rounds + i

theorem write_added {m : Mem w} (h0 : m.read 0 = 0) {i a b c d : UInt64} (h : i < slots w) :
    Added m (write m i a b c d h) i.toNat
      (some ⟨⟨a.toNat, b.toNat⟩, c.toNat, d.toNat⟩) where
  same j _ hj := write_low hj
  good e he := by
    cases he
    refine ⟨by rw [write_low (by decide)]; exact h0, ?_⟩
    rw [rows_succ, rows_same (m := m) fun j _ hj => by
      rw [write_read, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    congr 2
    unfold row
    rw [write_read, ite_eq_left rfl, write_read, ite_eq_right (by omega), ite_eq_left rfl,
      write_read, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, write_read,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  bad e := nomatch e
  rounds := by simp

/-- `stop` is the range's end, or 0 for one that ends at 2^64. -/
theorem add_did {m : Mem w} (h0 : m.read 0 = 0) {i start stop low high : UInt64} {end_ : Nat}
    (h : i < slots w) (he : stop.toNat = end_ % 2 ^ 64) (hs : end_ ≤ 2 ^ 64)
    (small : ∀ e ∈ rows m i.toNat, e.span.start + e.span.length < 2 ^ 64) :
    Added m (add m i start stop low high h) i.toNat
      (fit (m.read 6).toNat (m.read 7).toNat (rows m i.toNat) start.toNat end_
        (low.toNat, high.toNat)) := by
  have b7 := (m.read 7).toNat_lt
  have c : (m.word 6 ≤ start ∧ start < stop ∧ stop ≤ m.word 7) ↔
      ((m.read 6).toNat ≤ start.toNat ∧ start.toNat < end_ ∧ end_ ≤ (m.read 7).toNat) := by
    simp only [Mem.word_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, he,
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    simp only [Nat.reducePow] at hs b7
    omega
  unfold add
  by_cases g : m.word 6 ≤ start ∧ start < stop ∧ stop ≤ m.word 7
  · rw [ite_eq_left g]
    have g' := c.mp g
    have es : stop.toNat = end_ := by rw [he, Nat.mod_eq_of_lt (by omega)]
    have el : (stop - start).toNat = end_ - start.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt g.2.1), es]
    have a := write_added h0 (a := start) (b := stop - start) (c := low) (d := high) h
    have ar : (write m i start (stop - start) low high h).rounds = m.rounds := write_rounds
    generalize write m i start (stop - start) low high h = m1 at a ar ⊢
    have r1 := (a.good _ rfl).2
    have ri : rows m1 i.toNat = rows m i.toNat := by
      rw [rows_succ] at r1
      exact (List.append_inj' r1 rfl).1
    have rj : ∀ j < i.toNat, row m1 j ∈ rows m i.toNat := fun j hj => by
      rw [← ri]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have l := apart_did m1 i start stop (Nat.le_of_lt ((slot_lt m i).mp h))
      fun j hj => small _ (rj j hj)
    have f : (∀ j < i.toNat, Clear start.toNat stop.toNat (row m1 j)) ↔
        ∀ e ∈ rows m i.toNat, e.span.length = 0 ∨ end_ ≤ e.span.start ∨
          e.span.start + e.span.length ≤ start.toNat := by
      rw [← ri, es]
      constructor
      · intro x e he
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
        exact x j (List.mem_range.mp hj)
      · intro x j hj
        exact x _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    refine ⟨fun j hj hj' => (l.same j hj).trans (a.same j hj hj'), fun e hx => ?_, fun hx => ?_,
      Nat.le_trans l.rounds ?_⟩
    · unfold fit at hx
      split at hx
      case isFalse => cases hx
      next x =>
        cases hx
        refine ⟨(l.good (f.mpr x.2.2.2)).trans (a.good _ rfl).1, ?_⟩
        rw [rows_same fun j hj _ => l.same j (by omega), r1, el]
    · unfold fit at hx
      split at hx
      · cases hx
      next x => exact l.bad fun y => x ⟨g'.1, g'.2.1, g'.2.2, f.mp y⟩
    · omega
  · rw [ite_eq_right g]
    have n : fit (m.read 6).toNat (m.read 7).toNat (rows m i.toNat) start.toNat end_
        (low.toNat, high.toNat) = none := ite_eq_right fun x => g (c.mpr ⟨x.1, x.2.1, x.2.2.1⟩)
    rw [n]
    exact ⟨fun j hj _ => by rw [Mem.read_put, ite_eq_right (by simpa using hj)],
      fun _ e => (nomatch e), fun _ => by simp, by simp⟩

/-! ## All of them -/

/-- What reading the entries leaves in the words. -/
structure Listed (m m' : Mem w) (count : Nat) (answer : Option (List Entry)) : Prop where
  /-- What is remembered stays. -/
  same : ∀ j, j ≠ 0 → j < 32 → m'.read j = m.read j
  /-- Accepted entries are in their rows. -/
  good : ∀ l, answer = some l → m'.read 0 = 0 ∧ rows m' count = l
  /-- Else the table is refused. -/
  bad : answer = none → m'.read 0 = 2
  /-- Each round looks at the entries before its own. -/
  rounds : m'.rounds ≤ m.rounds + count * count + count

theorem list_none {read : List Entry → Nat → Option Entry} {k count : Nat} (h : list read k = none)
    (le : k ≤ count) : list read count = none := by
  induction le with
  | refl => exact h
  | step _ ih => unfold list; rw [ih]; rfl

theorem list_all {read : List Entry → Nat → Option Entry} {P : Entry → Prop}
    (each : ∀ before i e, read before i = some e → P e) :
    ∀ {count l}, list read count = some l → ∀ e ∈ l, P e := by
  intro count
  induction count with
  | zero => intro l h; cases h; intro _ he; cases he
  | succ k ih =>
    intro l h
    unfold list at h
    cases e : list read k with
    | none => rw [e] at h; cases h
    | some before =>
      rw [e] at h
      simp only [bind, Option.bind] at h
      cases e' : read before k with
      | none => rw [e'] at h; cases h
      | some new =>
        rw [e'] at h
        cases h
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ih e x hx
        · rw [List.mem_singleton.mp hx]; exact each _ _ _ e'

theorem list_length {read : List Entry → Nat → Option Entry} :
    ∀ {count l}, list read count = some l → l.length = count := by
  intro count
  induction count with
  | zero => intro l h; cases h; rfl
  | succ k ih =>
    intro l h
    unfold list at h
    cases e : list read k with
    | none => rw [e] at h; cases h
    | some before =>
      rw [e] at h
      simp only [bind, Option.bind] at h
      cases e' : read before k with
      | none => rw [e'] at h; cases h
      | some new => rw [e'] at h; cases h; simp [ih e]

/-- The loop over all entries, from what it does for one. -/
theorem list_did {m : Mem w} {count : UInt64} (h0 : m.read 0 = 0) (hc : count.toNat ≤ room w)
    {act : (m : Mem w) → (i : UInt64) → i < slots w → Mem w}
    {read : List Entry → Nat → Option Entry} {top : Nat} (ht : top < 2 ^ 64)
    (each : ∀ before i e, read before i = some e → e.span.start + e.span.length ≤ top)
    (does : ∀ (m' : Mem w) (i : UInt64) (h : i < slots w), m'.read 0 = 0 →
      (∀ j, j ≠ 0 → j < 32 → m'.read j = m.read j) → i.toNat < count.toNat →
      (∀ e ∈ rows m' i.toNat, e.span.start + e.span.length < 2 ^ 64) →
      Added m' (act m' i h) i.toNat (read (rows m' i.toNat) i.toNat)) :
    Listed m (loop count 0 m fun i m =>
      if h : i < slots w then
        let m := act m i h
        if m.word 0 = 0 then .again (i + 1) m else .stop m
      else .stop (m.put 0 2)) count.toNat (list read count.toNat) := by
  refine loop_rule
    (P := fun left i m' => i.toNat + left = count.toNat ∧
      (∀ j, j ≠ 0 → j < 32 → m'.read j = m.read j) ∧ m'.read 0 = 0 ∧
      list read i.toNat = some (rows m' i.toNat) ∧
      m'.rounds ≤ m.rounds + i.toNat * count.toNat + i.toNat)
    (Q := fun m' => Listed m m' count.toNat (list read count.toNat))
    ?_ ?_ ⟨by simp, fun _ _ _ => rfl, h0, by simp [list, rows], by simp⟩
  · intro left i m' ⟨h1, h2, h3, h4, h5⟩
    have hi : i < slots w := by rw [slot_lt m]; omega
    have e : (i + 1).toNat = i.toNat + 1 := by
      have := count.toNat_lt; simp only [UInt64.toNat_add, UInt64.toNat_ofNat]; omega
    have a := does m'.tick i hi h3 h2 (by omega)
      fun e he => Nat.lt_of_le_of_lt (list_all each h4 e he) ht
    have same : ∀ j, j ≠ 0 → j < 32 → (act m'.tick i hi).read j = m.read j :=
      fun j hj hj' => (a.same j hj hj').trans (h2 j hj hj')
    have r := a.rounds
    have ar : rows m'.tick i.toNat = rows m' i.toNat := rfl
    rw [ar] at a
    have mul : i.toNat * count.toNat + i.toNat ≤ (i.toNat + 1) * count.toNat := by
      rw [Nat.succ_mul]; omega
    simp only [Mem.rounds_tick] at r
    dsimp only
    rw [dite_eq_left hi]
    cases x : read (rows m' i.toNat) i.toNat with
    | some new =>
      obtain ⟨g0, g1⟩ := a.good new x
      rw [ite_eq_left (by simpa using g0)]
      refine ⟨by omega, same, g0, ?_, by rw [e]; omega⟩
      rw [e, g1]
      unfold list
      rw [h4]
      simp only [bind, Option.bind, x]
      rfl
    | none =>
      have b := a.bad x
      rw [ite_eq_right (by simp [b])]
      have n : list read count.toNat = none := by
        refine list_none (k := i.toNat + 1) ?_ (by omega)
        unfold list
        rw [h4]
        simp only [bind, Option.bind, x]
      have : (i.toNat + 1) * count.toNat ≤ count.toNat * count.toNat :=
        Nat.mul_le_mul_right _ (by omega)
      exact ⟨same, fun l hl => (by rw [n] at hl; cases hl), fun _ => b, by omega⟩
  · intro i m' ⟨h1, h2, h3, h4, h5⟩
    have e : i.toNat = count.toNat := h1
    rw [e] at h4 h5
    exact ⟨h2, fun l hl => ⟨h3, by rw [h4] at hl; exact Option.some.inj hl⟩,
      fun n => (by rw [h4] at n; cases n), h5⟩

end LeanBoot.Core.Partition

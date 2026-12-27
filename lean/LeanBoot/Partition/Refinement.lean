-- SPDX-License-Identifier: MIT
import LeanBoot.DeviceTree.Refinement.Linked
import LeanBoot.Partition.Impl
import LeanBoot.Partition.Spec
import LeanBoot.Rows.Refinement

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

/-!
# Partition tables: what each call does
-/

namespace LeanBoot.Core.Partition

open LeanBoot.Spec.Partition (Entry Header Refusal fit list)
open Rows

variable {n w : UInt64}

/-- What a status and the answer beside it mean. -/
noncomputable def outcome {α : Type} (m : Mem w) (answer : α) : Except Refusal α :=
  if m.read 0 = 0 then .ok answer else if m.read 0 = 1 then .error .invalid else .error .refused

/-- The header that the words tell of. -/
noncomputable def told (m : Mem w) : Header where
  place := (m.read 1).toNat
  count := (m.read 3).toNat
  each := (m.read 4).toNat
  checksum := (m.read 5).toNat
  low := (m.read 6).toNat
  high := (m.read 7).toNat

/-! ## Headers -/

theorem headerSize_eq (t : Input n) :
    (headerSize t).toNat = (Spec.Partition.headerSize t.view).getD 0 ∧
      (headerSize t = 0 ↔ Spec.Partition.headerSize t.view = none) := by
  have e0 : (long t 0).toNat = t.view.little 0 8 := long_eq t 0 (by decide)
  have e12 : (load t 12).toNat = t.view.little 12 4 := load_eq t 12 (by decide)
  have c : (long t 0 = 0x5452415020494645 ∧ 92 ≤ load t 12 ∧ load t 12 ≤ n) ↔
      (t.view.little 0 8 = 0x5452415020494645 ∧ 92 ≤ t.view.little 12 4 ∧
        t.view.little 12 4 ≤ t.view.size) := by
    rw [← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, e0, e12]
    exact Iff.rfl
  unfold headerSize Spec.Partition.headerSize
  dsimp only
  by_cases g : long t 0 = 0x5452415020494645 ∧ 92 ≤ load t 12 ∧ load t 12 ≤ n
  · rw [ite_eq_left g, ite_eq_left (c.mp g)]
    refine ⟨e12, fun z => ?_, fun z => nomatch z⟩
    have := (c.mp g).2.1
    rw [← e12, z] at this
    exact absurd this (by decide)
  · rw [ite_eq_right g, ite_eq_right (mt c.mpr g)]
    exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- What the words hold once a header was accepted. -/
structure Ready (m : Mem w) : Prop where
  /-- It was. -/
  fine : m.read 0 = 0
  /-- There is a row for each entry. -/
  few : (m.read 3).toNat ≤ room w
  /-- Their number has 32 bits. -/
  count : (m.read 3).toNat < 4294967296
  /-- They are not too large. -/
  each : (m.read 4).toNat ≤ 512
  /-- What is still to be read. -/
  bytes : (m.read 2).toNat = (m.read 3).toNat * (m.read 4).toNat

theorem header_did (t : Input n) (blocks lba checksum : UInt64) (m : Mem w) :
    outcome (header t blocks lba checksum m) (told (header t blocks lba checksum m)) =
      Spec.Partition.header (room w) blocks.toNat lba.toNat checksum.toNat t.view ∧
    ((header t blocks lba checksum m).read 0 = 0 → Ready (header t blocks lba checksum m)) ∧
    (header t blocks lba checksum m).rounds = m.rounds := by
  have e16 : (load t 16).toNat = t.view.little 16 4 := load_eq t 16 (by decide)
  have e24 : (long t 24).toNat = t.view.little 24 8 := long_eq t 24 (by decide)
  have e40 : (long t 40).toNat = t.view.little 40 8 := long_eq t 40 (by decide)
  have e48 : (long t 48).toNat = t.view.little 48 8 := long_eq t 48 (by decide)
  have e72 : (long t 72).toNat = t.view.little 72 8 := long_eq t 72 (by decide)
  have e80 : (load t 80).toNat = t.view.little 80 4 := load_eq t 80 (by decide)
  have e84 : (load t 84).toNat = t.view.little 84 4 := load_eq t 84 (by decide)
  have e88 : (load t 88).toNat = t.view.little 88 4 := load_eq t 88 (by decide)
  have b80 : t.view.little 80 4 < 4294967296 := little_lt t.view 4 80
  have c1 : (headerSize t = 0 ∨ checksum ≠ load t 16 ∨ long t 24 ≠ lba ∨ load t 84 < 128) ↔
      (Spec.Partition.headerSize t.view = none ∨ checksum.toNat ≠ t.view.little 16 4 ∨
        t.view.little 24 8 ≠ lba.toNat ∨ t.view.little 84 4 < 128) := by
    rw [(headerSize_eq t).2, Ne, Ne, ← UInt64.toNat_inj, ← UInt64.toNat_inj,
      UInt64.lt_iff_toNat_lt, e16, e24, e84]
    exact Iff.rfl
  have c2 : (slots w < load t 80 ∨ 512 < load t 84) ↔
      (room w < t.view.little 80 4 ∨ Spec.Partition.largest < t.view.little 84 4) := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, slots_eq m, e80, e84]; exact Iff.rfl
  generalize hm : header t blocks lba checksum m = m'
  unfold header at hm
  unfold Spec.Partition.header
  dsimp only at hm ⊢
  by_cases g1 : headerSize t = 0 ∨ checksum ≠ load t 16 ∨ long t 24 ≠ lba ∨ load t 84 < 128
  · rw [ite_eq_left g1] at hm
    subst hm
    rw [ite_eq_left (c1.mp g1)]
    refine ⟨by simp [outcome], fun z => ?_, by simp⟩
    simp at z
  · rw [ite_eq_right g1] at hm
    rw [ite_eq_right (mt c1.mpr g1)]
    by_cases g2 : slots w < load t 80 ∨ 512 < load t 84
    · rw [ite_eq_left g2] at hm
      subst hm
      rw [ite_eq_left (c2.mp g2)]
      refine ⟨by simp [outcome], fun z => ?_, by simp⟩
      simp at z
    · rw [ite_eq_right g2] at hm
      rw [ite_eq_right (mt c2.mpr g2)]
      have hi : (if long t 48 < blocks then long t 48 + 1 else blocks).toNat =
          min (t.view.little 48 8 + 1) blocks.toNat := by
        have := blocks.toNat_lt
        by_cases l : long t 48 < blocks
        · have l' := UInt64.lt_iff_toNat_lt.mp l
          rw [ite_eq_left l, UInt64.toNat_add, UInt64.toNat_one, e48]; omega
        · have l' := mt UInt64.lt_iff_toNat_lt.mpr l
          rw [ite_eq_right l]; omega
      generalize (if long t 48 < blocks then long t 48 + 1 else blocks) = high at hi hm
      subst hm
      have g2' := mt c2.mpr g2
      rw [not_or, Nat.not_lt, Nat.not_lt] at g2'
      have each : t.view.little 84 4 ≤ 512 := g2'.2
      have mul : t.view.little 80 4 * t.view.little 84 4 ≤ 4294967296 * 512 :=
        Nat.mul_le_mul (Nat.le_of_lt b80) each
      refine ⟨?_, fun _ => ⟨by simp, ?_, ?_, ?_, ?_⟩, by simp⟩
      · simp [outcome, told, e72, e80, e84, e88, e40, hi]
      · simpa [e80] using g2'.1
      · simpa [e80] using b80
      · simpa [e84] using each
      · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          Nat.reduceEqDiff, ite_true, ite_false, UInt64.toNat_mul, e80, e84]
        omega

/-! ## The entries of a GPT -/

theorem fit_top {low high start stop : Nat} {before : List Entry} {signature : Nat × Nat}
    {e : Entry} (h : fit low high before start stop signature = some e) :
    e.span.start + e.span.length ≤ high := by
  unfold fit at h
  split at h
  · cases h; dsimp only; omega
  · cases h

theorem gptEntry_top {h : Header} {entries : Bytes} {before : List Entry} {i : Nat} {e : Entry}
    (x : Spec.Partition.gptEntry h entries before i = some e) :
    e.span.start + e.span.length ≤ h.high := by
  unfold Spec.Partition.gptEntry at x
  dsimp only at x
  split at x
  · cases x; simp [Entry.unused]
  · exact fit_top x

theorem gptEntry_did (t : Input n) {m : Mem w} (r : Ready m) {i : UInt64} (h : i < slots w)
    (hi : i.toNat < (m.read 3).toNat)
    (small : ∀ e ∈ rows m i.toNat, e.span.start + e.span.length < 2 ^ 64) :
    Added m (gptEntry t i m h) i.toNat
      (Spec.Partition.gptEntry (told m) t.view (rows m i.toNat) i.toNat) := by
  have mul : i.toNat * (m.read 4).toNat ≤ 4294967296 * 512 :=
    Nat.mul_le_mul (by have := r.count; omega) r.each
  have ea : (i * m.word 4).toNat = i.toNat * (told m).each := by
    simp only [Mem.word_eq, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      told]
    omega
  have eb : i.toNat * (told m).each ≤ 4294967296 * 512 := mul
  unfold gptEntry Spec.Partition.gptEntry
  dsimp only
  generalize i * m.word 4 = a at ea
  rw [← ea] at eb ⊢
  have p : ∀ k : UInt64, k.toNat ≤ 40 → (a + k).toNat = a.toNat + k.toNat := fun k hk => by
    rw [UInt64.toNat_add]; omega
  have l : ∀ k : UInt64, k.toNat ≤ 40 → (long t (a + k)).toNat =
      t.view.little (a.toNat + k.toNat) 8 := fun k hk => by
    rw [long_eq t _ (by rw [p k hk]; omega), p k hk]
  have l0 : (long t a).toNat = t.view.little a.toNat 8 := long_eq t a (by omega)
  have c : (long t a = 0 ∧ long t (a + 8) = 0) ↔
      (t.view.little a.toNat 8 = 0 ∧ t.view.little (a.toNat + 8) 8 = 0) := by
    rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, l0, l 8 (by decide)]; exact Iff.rfl
  by_cases z : long t a = 0 ∧ long t (a + 8) = 0
  · rw [ite_eq_left z, ite_eq_left (c.mp z)]
    exact write_added r.fine h
  · rw [ite_eq_right z, ite_eq_right (mt c.mpr z)]
    have b := little_lt t.view 8 (a.toNat + 40)
    have e40 : (long t (a + 40)).toNat = t.view.little (a.toNat + 40) 8 := l 40 (by decide)
    have := add_did r.fine (start := long t (a + 32)) (stop := long t (a + 40) + 1)
      (low := long t (a + 16)) (high := long t (a + 24))
      (end_ := t.view.little (a.toNat + 40) 8 + 1) h
      (by rw [UInt64.toNat_add, e40]; rfl) (by omega) small
    rw [l 32 (by decide), l 16 (by decide), l 24 (by decide)] at this
    exact this

/-- What the entries call answers, after a header that was accepted or not. -/
theorem gpt_did (t : Input n) (checksum : UInt64) {m : Mem w} (r : m.read 0 = 0 → Ready m) :
    outcome (gpt t checksum m) (rows (gpt t checksum m) (m.read 3).toNat) =
      (outcome m (told m)).bind (Spec.Partition.gpt · checksum.toNat t.view) ∧
    (gpt t checksum m).rounds ≤ m.rounds + room w * room w + room w := by
  unfold gpt
  by_cases z : m.read 0 = 0
  · have r := r z
    rw [ite_eq_right (by simpa using z)]
    have o : outcome m (told m) = .ok (told m) := ite_eq_left z
    rw [o]
    simp only [Except.bind, Spec.Partition.gpt]
    have c : (n ≠ m.word 2 ∨ checksum ≠ m.word 5) ↔
        (t.view.size ≠ (told m).count * (told m).each ∨ checksum.toNat ≠ (told m).checksum) := by
      have := r.bytes
      rw [Ne, Ne, ← UInt64.toNat_inj, ← UInt64.toNat_inj]
      simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, this]
      exact Iff.rfl
    by_cases g : n ≠ m.word 2 ∨ checksum ≠ m.word 5
    · rw [ite_eq_left g, ite_eq_left (c.mp g)]
      exact ⟨by simp [outcome], by simp; omega⟩
    · rw [ite_eq_right g, ite_eq_right (mt c.mpr g)]
      have d := list_did (m := m) (count := m.word 3) z (by simpa using r.few)
        (act := fun m i h => gptEntry t i m h)
        (read := Spec.Partition.gptEntry (told m) t.view) (top := (told m).high)
        (UInt64.toNat_lt _) (fun _ _ _ => gptEntry_top) (fun m' i h h0 same hi small => by
          have e : told m' = told m := by
            unfold told
            rw [same 1 (by decide) (by decide), same 3 (by decide) (by decide),
              same 4 (by decide) (by decide), same 5 (by decide) (by decide),
              same 6 (by decide) (by decide), same 7 (by decide) (by decide)]
          rw [← e]
          refine gptEntry_did t ⟨h0, ?_, ?_, ?_, ?_⟩ h ?_ small
          · rw [same 3 (by decide) (by decide)]; exact r.few
          · rw [same 3 (by decide) (by decide)]; exact r.count
          · rw [same 4 (by decide) (by decide)]; exact r.each
          · rw [same 2 (by decide) (by decide), same 3 (by decide) (by decide),
              same 4 (by decide) (by decide)]; exact r.bytes
          · rw [same 3 (by decide) (by decide)]; simpa using hi)
      have ec : (m.word 3).toNat = (told m).count := by simp [told]
      have few : (told m).count ≤ room w := r.few
      rw [ec] at d
      have b := d.rounds
      have mul := Nat.mul_le_mul few few
      dsimp only at d b ⊢
      refine ⟨?_, by omega⟩
      show outcome _ (rows _ (told m).count) = _
      cases x : list (Spec.Partition.gptEntry (told m) t.view) (told m).count with
      | some l => obtain ⟨g0, g1⟩ := d.good l x; rw [outcome, ite_eq_left g0, g1]
      | none => rw [outcome, d.bad x]; rfl
  · rw [ite_eq_left (by simpa using z)]
    refine ⟨?_, by omega⟩
    unfold outcome
    rw [ite_eq_right z, ite_eq_right z]
    split <;> rfl

/-! ## Classic MBRs -/

theorem mbrEntry_top {blocks : Nat} {block : Bytes} {before : List Entry} {i : Nat} {e : Entry}
    (x : Spec.Partition.mbrEntry blocks block before i = some e) :
    e.span.start + e.span.length ≤ blocks := by
  unfold Spec.Partition.mbrEntry at x
  split at x
  · exact fit_top x
  · cases x; simp [Entry.unused]

theorem place_eq (i : UInt64) (hi : i.toNat < 4) (k : UInt64) (hk : k.toNat ≤ 458) :
    (k + 16 * i).toNat = k.toNat + 16 * i.toNat := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat]; omega

theorem kind_eq (t : Input n) {i : UInt64} (hi : i.toNat < 4) :
    (kind t i).toNat = (t.view.byte (450 + 16 * i.toNat)).toNat := by
  unfold kind
  rw [at_eq, place_eq i hi 450 (by decide)]; rfl

theorem length_eq (t : Input n) {i : UInt64} (hi : i.toNat < 4) :
    (length t i).toNat = t.view.little (458 + 16 * i.toNat) 4 := by
  have e := place_eq i hi 458 (by decide)
  unfold length
  rw [load_eq t _ (by rw [e, show (458 : UInt64).toNat = 458 from rfl]; omega), e]; rfl

theorem used_iff (t : Input n) {i : UInt64} (hi : i.toNat < 4) :
    (kind t i ≠ 0 ∧ length t i ≠ 0) ↔ Spec.Partition.mbrUsed t.view i.toNat = true := by
  rw [Spec.Partition.mbrUsed, decide_eq_true_iff, Ne, Ne, Ne, Ne, ← UInt64.toNat_inj,
    ← UInt64.toNat_inj, ← UInt8.toNat_inj, kind_eq t hi, length_eq t hi]
  exact Iff.rfl

theorem noGpt_iff (t : Input n) {i : UInt64} (hi : i.toNat < 4) :
    noGpt t i = true ↔ t.view.byte (450 + 16 * i.toNat) ≠ 0xee := by
  rw [noGpt, decide_eq_true_iff, Ne, Ne, ← UInt64.toNat_inj, ← UInt8.toNat_inj, kind_eq t hi]
  exact Iff.rfl

theorem isMbr_iff (t : Input n) : isMbr t = true ↔
    t.view.little 510 2 = 0xaa55 ∧ (∀ i < 4, t.view.byte (450 + 16 * i) ≠ 0xee) ∧
      ∃ i < 4, Spec.Partition.mbrUsed t.view i = true := by
  have e : t.half 510 = 0xaa55 ↔ t.view.little 510 2 = 0xaa55 := by
    rw [← UInt64.toNat_inj, half_eq t 510 (by decide)]; exact Iff.rfl
  have u : ∀ i : UInt64, i.toNat < 4 →
      (used t i = true ↔ Spec.Partition.mbrUsed t.view i.toNat = true) := fun i hi => by
    rw [used, decide_eq_true_iff]; exact used_iff t hi
  simp only [isMbr, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, e]
  rw [noGpt_iff t (i := 0) (by decide), noGpt_iff t (i := 1) (by decide),
    noGpt_iff t (i := 2) (by decide), noGpt_iff t (i := 3) (by decide),
    u 0 (by decide), u 1 (by decide), u 2 (by decide), u 3 (by decide)]
  constructor
  · rintro ⟨⟨⟨⟨⟨s, c0⟩, c1⟩, c2⟩, c3⟩, x⟩
    refine ⟨s, fun i hi => ?_, ?_⟩
    · match i, hi with
      | 0, _ => exact c0
      | 1, _ => exact c1
      | 2, _ => exact c2
      | 3, _ => exact c3
    · rcases x with ((x | x) | x) | x
      · exact ⟨0, by decide, x⟩
      · exact ⟨1, by decide, x⟩
      · exact ⟨2, by decide, x⟩
      · exact ⟨3, by decide, x⟩
  · rintro ⟨s, c, i, hi, x⟩
    refine ⟨⟨⟨⟨⟨s, c 0 (by decide)⟩, c 1 (by decide)⟩, c 2 (by decide)⟩, c 3 (by decide)⟩, ?_⟩
    match i, hi with
    | 0, _ => exact .inl (.inl (.inl x))
    | 1, _ => exact .inl (.inl (.inr x))
    | 2, _ => exact .inl (.inr x)
    | 3, _ => exact .inr x

theorem mbrEntry_did (t : Input n) (blocks : UInt64) {m : Mem w} (h0 : m.read 0 = 0)
    (h6 : m.read 6 = 0) (h7 : m.read 7 = blocks) {i : UInt64} (h : i < slots w)
    (hi : i.toNat < 4)
    (small : ∀ e ∈ rows m i.toNat, e.span.start + e.span.length < 2 ^ 64) :
    Added m (mbrEntry t i m h) i.toNat
      (Spec.Partition.mbrEntry blocks.toNat t.view (rows m i.toNat) i.toNat) := by
  unfold mbrEntry Spec.Partition.mbrEntry
  by_cases u : kind t i ≠ 0 ∧ length t i ≠ 0
  · rw [ite_eq_left u, ite_eq_left ((used_iff t hi).mp u)]
    have p := place_eq i hi 454 (by decide)
    have es : (load t (454 + 16 * i)).toNat = t.view.little (454 + 16 * i.toNat) 4 := by
      rw [load_eq t _ (by rw [p, show (454 : UInt64).toNat = 454 from rfl]; omega), p]; rfl
    have b0 := little_lt t.view 4 (454 + 16 * i.toNat)
    have b1 := little_lt t.view 4 (458 + 16 * i.toNat)
    have := add_did h0 (start := load t (454 + 16 * i))
      (stop := load t (454 + 16 * i) + length t i) (low := load t 440) (high := 0)
      (end_ := t.view.little (454 + 16 * i.toNat) 4 + t.view.little (458 + 16 * i.toNat) 4) h
      (by rw [UInt64.toNat_add, es, length_eq t hi]) (by omega) small
    rw [es, load_eq t 440 (by decide), h6, h7] at this
    exact this
  · rw [ite_eq_right u, ite_eq_right (mt (used_iff t hi).mpr u)]
    exact write_added h0 h

theorem mbr_did (t : Input n) (blocks : UInt64) (m : Mem w) :
    outcome (mbr t blocks m) (rows (mbr t blocks m) 4) =
      Spec.Partition.mbr (room w) blocks.toNat t.view ∧
    (mbr t blocks m).rounds ≤ m.rounds + 20 := by
  unfold mbr Spec.Partition.mbr
  by_cases g : isMbr t = true
  · rw [ite_eq_left g, ite_eq_left ((isMbr_iff t).mp g)]
    have c : slots w < 4 ↔ room w < 4 := by
      rw [UInt64.lt_iff_toNat_lt, slots_eq m]; exact Iff.rfl
    by_cases f : slots w < 4
    · rw [ite_eq_left f, ite_eq_left (c.mp f)]
      exact ⟨by simp [outcome], by simp⟩
    · rw [ite_eq_right f, ite_eq_right (mt c.mpr f)]
      have f' := mt c.mpr f
      generalize hm : (((m.put 0 0).put 3 4).put 6 0).put 7 blocks = m0
      have h0 : m0.read 0 = 0 := by rw [← hm]; simp
      have h6 : m0.read 6 = 0 := by rw [← hm]; simp
      have h7 : m0.read 7 = blocks := by rw [← hm]; simp
      have hr : m0.rounds = m.rounds := by rw [← hm]; rfl
      have d := list_did (m := m0) (count := 4) h0
        (by rw [show (4 : UInt64).toNat = 4 from rfl]; omega)
        (act := fun m i h => mbrEntry t i m h)
        (read := Spec.Partition.mbrEntry blocks.toNat t.view) (top := blocks.toNat)
        (UInt64.toNat_lt _) (fun _ _ _ => mbrEntry_top) (fun m' i h h0' same hi small =>
          mbrEntry_did t blocks h0' ((same 6 (by decide) (by decide)).trans h6)
            ((same 7 (by decide) (by decide)).trans h7) h hi small)
      rw [show (4 : UInt64).toNat = 4 from rfl] at d
      have b := d.rounds
      dsimp only at d b ⊢
      refine ⟨?_, by omega⟩
      cases x : list (Spec.Partition.mbrEntry blocks.toNat t.view) 4 with
      | some l => obtain ⟨g0, g1⟩ := d.good l x; rw [outcome, ite_eq_left g0, g1]
      | none => rw [outcome, d.bad x]; rfl
  · rw [ite_eq_right g, ite_eq_right (mt (isMbr_iff t).mpr g)]
    exact ⟨by simp [outcome], by simp⟩

end LeanBoot.Core.Partition

/-!
# Partition tables: the linked calls

`sizer`, `headers`, `lister` and `classics` are the four linked calls beside their specification.
-/

namespace LeanBoot.Core.Partition

open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Partition (Disk GptCopy Reads Source Table)
open LeanBoot.Spec.Partition (Entry Header Refusal)
open Rows

-- Otherwise Lean may try to compute them, where it only has to see that two of them are the same.
attribute [local irreducible] headerSize header gpt mbr Spec.Partition.header Spec.Partition.gpt
  Spec.Partition.mbr Spec.Partition.headerSize

/-- The words after a block was asked for the size of its header. -/
def asked (s : Sizes) (block : Nat → UInt8) (earlier : Nat → UInt64) : Mem s.words :=
  sizeCall s.bytes s.words (input s.bytes block) (s.mem earlier)

/-- What the call `lean_boot_gpt_size` answers. -/
noncomputable def sized (s : Sizes) (block : Nat → UInt8) (earlier : Nat → UInt64) : Option Nat :=
  let size := (asked s block earlier).read 0
  if size = 0 then none else some size.toNat

theorem sized_did (s : Sizes) (block : Nat → UInt8) (earlier : Nat → UInt64) :
    sized s block earlier = Spec.Partition.headerSize (bytes s.bytes.toNat block) := by
  have h := headerSize_eq (input s.bytes block)
  rw [input_view] at h
  simp only [sized, asked, sizeCall, after_eq, Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.zero_mod, ite_true]
  by_cases z : headerSize (input s.bytes block) = 0
  · rw [ite_eq_left z, h.2.mp z]
  · rw [ite_eq_right z, h.1]
    cases x : Spec.Partition.headerSize (bytes s.bytes.toNat block) with
    | none => exact absurd (h.2.mpr x) z
    | some _ => rfl

theorem sized_rounds (s : Sizes) (block : Nat → UInt8) (earlier : Nat → UInt64) :
    spent (asked s block earlier) = 0 := by
  unfold asked sizeCall; rw [after_eq, ← spent_eq, Mem.rounds_put]; rfl

/-- The linked call `lean_boot_gpt_size` beside its specification. Its input is the block and
what the words held before. -/
noncomputable abbrev sizer :
    LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64)) (Option Nat) where
  specification s i := Spec.Partition.headerSize (bytes s.bytes.toNat i.1)
  running s i := sized s i.1 i.2
  rounds s i := spent (asked s i.1 i.2)
  budget _ := 0

theorem sizer_kept : sizer.Promise where
  equal s i := sized_did s i.1 i.2
  bounded s i := Nat.le_of_eq (sized_rounds s i.1 i.2)

/-- What is asked of a block that may be a GPT header. -/
structure Question where
  /-- The block. -/
  block : Nat → UInt8
  /-- What the words held before. -/
  earlier : Nat → UInt64
  /-- How many blocks the disk has. -/
  blocks : UInt64
  /-- Which block it is. -/
  lba : UInt64
  /-- Its checksum. -/
  checksum : UInt64

/-- What the core must answer to it. -/
def Question.answer (s : Sizes) (q : Question) : Except Refusal Header :=
  Spec.Partition.header (room s.words) q.blocks.toNat q.lba.toNat q.checksum.toNat
    (bytes s.bytes.toNat q.block)

/-- The words after a header was read. -/
def headed (s : Sizes) (q : Question) : Mem s.words :=
  headerCall s.bytes s.words q.blocks q.lba q.checksum (input s.bytes q.block) (s.mem q.earlier)

theorem headed_did (s : Sizes) (q : Question) :
    outcome (headed s q) (told (headed s q)) = q.answer s ∧
      ((headed s q).read 0 = 0 → Ready (headed s q)) ∧ spent (headed s q) = 0 := by
  have h := header_did (input s.bytes q.block) q.blocks q.lba q.checksum (s.mem q.earlier)
  rw [input_view] at h
  have e : headed s q = header (input s.bytes q.block) q.blocks q.lba q.checksum
    (s.mem q.earlier) := by unfold headed headerCall; rw [after_eq]
  rw [← e, spent_eq (headed s q)] at h
  unfold Question.answer
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- The linked call `lean_boot_gpt_header` beside its specification. -/
noncomputable abbrev headers : LeanBoot.Core Sizes Question (Except Refusal Header) where
  specification s q := q.answer s
  running s q := outcome (headed s q) (told (headed s q))
  rounds s q := spent (headed s q)
  budget _ := 0

theorem headers_kept : headers.Promise where
  equal s q := (headed_did s q).1
  bounded s q := Nat.le_of_eq (headed_did s q).2.2

/-- What the entries are read from, after a header. -/
structure Rest where
  /-- How many bytes. -/
  size : UInt64
  /-- The bytes. -/
  entries : Nat → UInt8
  /-- Their checksum. -/
  checksum : UInt64

/-- What the core must answer after a header. -/
def Rest.answer (s : Sizes) (q : Question) (r : Rest) : Except Refusal (List Entry) :=
  (q.answer s).bind (Spec.Partition.gpt · r.checksum.toNat (bytes r.size.toNat r.entries))

/-- The words after the entries were read too. -/
def entered (s : Sizes) (q : Question) (r : Rest) : Mem s.words :=
  entriesCall r.size s.words r.checksum (input r.size r.entries) (headed s q)

/-- What the call `lean_boot_gpt_entries` answers after the one before it. -/
noncomputable def listed (s : Sizes) (q : Question) (r : Rest) : Except Refusal (List Entry) :=
  outcome (entered s q r) (rows (entered s q r) (told (headed s q)).count)

theorem entered_did (s : Sizes) (q : Question) (r : Rest) : listed s q r = r.answer s q ∧
    spent (entered s q r) ≤ room s.words * room s.words + room s.words := by
  obtain ⟨h1, h2, h3⟩ := headed_did s q
  have g := gpt_did (input r.size r.entries) r.checksum h2
  have e : entered s q r = gpt (input r.size r.entries) r.checksum (headed s q) := by
    unfold entered entriesCall; rw [after_eq]
  rw [← e, input_view, h1, spent_eq (headed s q), h3, Nat.zero_add,
    spent_eq (entered s q r)] at g
  exact g

/-- The linked call `lean_boot_gpt_entries` beside its specification. Its input is that of the
call before it, for the header, and its own. -/
noncomputable abbrev lister :
    LeanBoot.Core Sizes (Question × Rest) (Except Refusal (List Entry)) where
  specification s i := i.2.answer s i.1
  running s i := listed s i.1 i.2
  rounds s i := spent (entered s i.1 i.2)
  budget s := room s.words * room s.words + room s.words

theorem lister_kept : lister.Promise where
  equal s i := (entered_did s i.1 i.2).1
  bounded s i := (entered_did s i.1 i.2).2

/-- The words after block 0 was read as an MBR. -/
def divided (s : Sizes) (block : Nat → UInt8) (earlier : Nat → UInt64) (blocks : UInt64) :
    Mem s.words :=
  mbrCall s.bytes s.words blocks (input s.bytes block) (s.mem earlier)

/-- What the call `lean_boot_mbr` answers. -/
noncomputable def classic (s : Sizes) (block : Nat → UInt8) (earlier : Nat → UInt64)
    (blocks : UInt64) : Except Refusal (List Entry) :=
  outcome (divided s block earlier blocks) (rows (divided s block earlier blocks) 4)

theorem divided_did (s : Sizes) (block : Nat → UInt8) (earlier : Nat → UInt64)
    (blocks : UInt64) : classic s block earlier blocks =
      Spec.Partition.mbr (room s.words) blocks.toNat (bytes s.bytes.toNat block) ∧
      spent (divided s block earlier blocks) ≤ 20 := by
  have g := mbr_did (input s.bytes block) blocks (s.mem earlier)
  have e : divided s block earlier blocks = mbr (input s.bytes block) blocks (s.mem earlier) := by
    unfold divided mbrCall; rw [after_eq]
  rw [← e, input_view, show (s.mem earlier).rounds = 0 from rfl, Nat.zero_add,
    spent_eq (divided s block earlier blocks)] at g
  exact g

/-- The linked call `lean_boot_mbr` beside its specification. Its input is the block, what the
words held before, and the size of the disk. -/
noncomputable abbrev classics :
    LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64) × UInt64) (Except Refusal (List Entry))
    where
  specification s i :=
    Spec.Partition.mbr (room s.words) i.2.2.toNat (bytes s.bytes.toNat i.1)
  running s i := classic s i.1 i.2.1 i.2.2
  rounds s i := spent (divided s i.1 i.2.1 i.2.2)
  budget _ := 20

theorem classics_kept : classics.Promise where
  equal s i := (divided_did s i.1 i.2.1 i.2.2).1
  bounded s i := (divided_did s i.1 i.2.1 i.2.2).2

end LeanBoot.Core.Partition

-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Loader.Laid
import LeanBoot.Refinement.Loader.Parts

/-!
# Program loader: opening a file

The headers of the file, the loop over its sections and the last checks. Together the words
hold what `opened` in the specification says.
-/

namespace LeanBoot.Core.Loader

open LeanBoot.Spec.Loader (Cursor Next Part Program Refusal)
open Mem (word put)
open Rows

variable {n w : UInt64} (t : Input n) {m m' : Mem w}

/-- What the words say after the sections. -/
def Listed (m : Mem w) (a : Asked) : Except Refusal (List Part) → Prop
  | .ok ps => Read m a ps ∧ m.read 0 = 0
  | .error why => m.read 0 = status why

theorem status_ne (why : Refusal) : status why ≠ 0 := by cases why <;> decide

theorem sections_did (a : Asked) {table count headers : UInt64}
    (small : table.toNat < 2 ^ 34) (few : count.toNat < 65536)
    (fits : count.toNat + 1 ≤ room w) (pages : (m.read 1).toNat ≤ 2 ^ 20)
    (h0 : headers.toNat ≤ t.view.size) (h1 : Spec.Loader.up headers.toNat ≤ (m.read 1).toNat)
    (start : Listed m a (Spec.Loader.parts t.view headers.toNat table.toNat (m.read 1).toNat 0)) :
    Listed (sections t table count a.entry a.address a.length m) a
        (Spec.Loader.parts t.view headers.toNat table.toNat (m.read 1).toNat count.toNat) ∧
      Kept m (sections t table count a.entry a.address a.length m) ∧
      (sections t table count a.entry a.address a.length m).rounds ≤ m.rounds + count.toNat := by
  unfold sections
  refine loop_rule (P := fun left x m' => x.toNat + left = count.toNat ∧ Kept m m' ∧
      m'.rounds + left ≤ m.rounds + count.toNat ∧ ∃ ps,
        Spec.Loader.parts t.view headers.toNat table.toNat (m.read 1).toNat x.toNat = .ok ps ∧
          Read m' a ps ∧ m'.read 0 = 0)
    (Q := fun m' => Listed m' a
        (Spec.Loader.parts t.view headers.toNat table.toNat (m.read 1).toNat count.toNat) ∧
      Kept m m' ∧ m'.rounds ≤ m.rounds + count.toNat) ?_ ?_ ?_
  · rintro left x m' ⟨hx, k, r, ps, e, read, z⟩
    have x1 : (x + 1).toNat = x.toNat + 1 := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have hh : (table + 40 * x).toNat = table.toNat + 40 * x.toNat := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod]
      omega
    have one : m'.tick.read 1 = m.read 1 := k 1 (by decide) (by decide) (by decide) (by decide)
      (by decide)
    obtain ⟨len, laid⟩ := Spec.Loader.parts_ok h0 h1 e
    have read' : Read m'.tick a ps := ⟨read.each, read.stop, read.starts, read.table⟩
    obtain ⟨d, kept, rounds⟩ := section_did (m := m'.tick) t a read' (x := x + 1) hh (by omega)
      (by omega) (by omega) (by rw [one]; exact pages) (by rw [one]; exact laid.fits) z
    rw [one] at d
    dsimp only
    generalize section_ t (table + 40 * x) (x + 1) a.entry a.address a.length m'.tick = m1
      at d kept rounds
    have k1 : Kept m m1 := k.trans (m' := m') kept
    have r1 : m1.rounds = m'.rounds + 1 := rounds
    have zero : word m1 0 = m1.read 0 := Mem.word_eq ..
    have step : Spec.Loader.parts t.view headers.toNat table.toNat (m.read 1).toNat (x.toNat + 1) =
        (Spec.Loader.part t.view table.toNat (m.read 1).toNat x.toNat (Spec.Loader.stop ps)).map
          (fun p => ps ++ [p]) := by
      rw [Spec.Loader.parts, e]
      simp only [bind, Except.bind]
      cases Spec.Loader.part t.view table.toNat (m.read 1).toNat x.toNat (Spec.Loader.stop ps) <;> rfl
    rw [zero]
    split at d
    · next p ep =>
      rw [ep] at step
      rw [ite_eq_left d.2]
      exact ⟨by omega, k1, by omega, _, by rw [x1]; exact step, d⟩
    · next why ep =>
      rw [ep] at step
      rw [ite_eq_right (d ▸ status_ne why)]
      refine ⟨?_, k1, by omega⟩
      rw [Spec.Loader.parts_error (why := why) step (by omega)]
      exact d
  · rintro x m' ⟨hx, k, r, ps, e, read, z⟩
    rw [show count.toNat = x.toNat by omega, e]
    exact ⟨⟨read, z⟩, k, by omega⟩
  · exact ⟨by simp, fun _ _ _ _ _ _ => rfl, Nat.le_refl _, _, rfl, start⟩

/-- The refusal that a number names. -/
def refusal : Nat → Refusal
  | 1 => .foreign
  | 2 => .malformed
  | 3 => .writableCode
  | _ => .tooMany

/-- What the caller reads in the words after opening. -/
noncomputable def outcome (m : Mem w) : Except Refusal Program :=
  if m.read 0 = 0 then
    .ok ⟨(m.read 1).toNat, (m.read 2).toNat, (m.read 3).toNat, (m.read 4).toNat,
      (m.read 14).toNat, (List.range (m.read 5).toNat).map (partAt m), cursor m⟩
  else .error (refusal (m.read 0).toNat)

/-- What opening a file does. -/
structure Opened (m m' : Mem w) (size : Nat) (x : Except Refusal Program) : Prop where
  /-- The answer is there. -/
  right : outcome m' = x
  /-- The table of relocations can be walked. -/
  sane : Sane size (cursor m')
  /-- A refused file has none. -/
  none_ : m'.read 0 ≠ 0 → cursor m' = ⟨0, 0, 0, 0⟩
  /-- Pages are few. -/
  few : (m'.read 1).toNat ≤ 2 ^ 20
  /-- A round for each section. -/
  rounds : m'.rounds ≤ m.rounds + room w

theorem Sane.zero (size : Nat) : Sane size ⟨0, 0, 0, 0⟩ :=
  ⟨Nat.le_refl _, Nat.le_refl _, rfl, Nat.zero_le _, by decide, by decide⟩

theorem outcome_error {why : Refusal} (h : m.read 0 = status why) : outcome m = .error why := by
  unfold outcome
  rw [h, ite_eq_right (status_ne why)]
  cases why <;> rfl

theorem refused {size : Nat} {why : Refusal} {v : UInt64} (hv : v = status why)
    (c : cursor m = ⟨0, 0, 0, 0⟩) (few : (m.read 1).toNat ≤ 2 ^ 20) {m0 : Mem w}
    (r : m.rounds ≤ m0.rounds + room w) : Opened m0 (m.put 0 v) size (.error why) := by
  have c' : cursor (m.put 0 v) = ⟨0, 0, 0, 0⟩ := by rw [← c]; simp [cursor]
  exact ⟨outcome_error (by simp [hv]), c' ▸ Sane.zero _, fun _ => c', by simpa using few, r⟩

theorem Read.all {a : Asked} {ps : List Part} (r : Read m a ps) :
    (List.range ps.length).map (partAt m) = ps := by
  refine List.ext_getElem (by simp) fun i h h' => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact r.each i h'

/-- How the specification ends, once it has the parts. -/
def ended (a : Asked) (pages base subsystem align : Nat) (x : Except Refusal (List Part)) :
    Except Refusal Program := do
  let parts ← x
  if a.entry.toNat % 4 = 0 ∧ parts.any (·.runs a.entry.toNat) then
    let relocations ← Spec.Loader.table parts a.address.toNat a.length.toNat
    .ok ⟨pages, a.entry.toNat, base, subsystem, align, parts, relocations⟩
  else .error .malformed

theorem settle_did (a : Asked) {count : UInt64} {size pages : Nat} {m0 : Mem w}
    {x : Except Refusal (List Part)} (h : Listed m a x)
    (good : ∀ ps, x = .ok ps → ps.length = count.toNat + 1 ∧ Spec.Loader.Laid size pages ps)
    (few : count.toNat < 65536) (c : cursor m = ⟨0, 0, 0, 0⟩) (p : (m.read 1).toNat ≤ 2 ^ 20)
    (e : m.read 2 = a.entry) (r : m.rounds ≤ m0.rounds + room w) :
    Opened m0 (settle m count a.entry a.length) size
      (ended a (m.read 1).toNat (m.read 3).toNat (m.read 4).toNat (m.read 14).toNat x) := by
  have zero : word m 0 = m.read 0 := Mem.word_eq ..
  have eleven : word m 11 = m.read 11 := Mem.word_eq ..
  unfold settle
  rw [zero, eleven]
  cases x with
  | error why =>
    have h : m.read 0 = status why := h
    rw [ite_eq_right (h ▸ status_ne why)]
    exact ⟨outcome_error h, c ▸ Sane.zero _, fun _ => c, p, r⟩
  | ok ps =>
    obtain ⟨read, z⟩ := h
    obtain ⟨len, laid⟩ := good ps rfl
    rw [ite_eq_left z]
    have four : a.entry % 4 = 0 ↔ a.entry.toNat % 4 = 0 := by
      rw [← UInt64.toNat_inj]
      simp only [UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have starts : m.read 11 = 1 ↔ ps.any (·.runs a.entry.toNat) = true := by
      rw [read.starts]
      by_cases y : ps.any (·.runs a.entry.toNat) = true
      · simp [y]
      · simp [y]
    simp only [ended, bind, Except.bind]
    have both : (a.entry % 4 = 0 ∧ m.read 11 = 1) ↔
        (a.entry.toNat % 4 = 0 ∧ ps.any (·.runs a.entry.toNat) = true) := and_congr four starts
    by_cases ok : a.entry % 4 = 0 ∧ m.read 11 = 1
    · rw [ite_eq_left ok, ite_eq_left (both.mp ok)]
      have c1 : (count + 1).toNat = ps.length := by
        rw [len]
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
      have twelve : word (put m 5 (count + 1)) 12 = m.read 12 := by simp
      have cur : cursor (put m 5 (count + 1)) = ⟨0, 0, 0, 0⟩ := by rw [← c]; simp [cursor]
      rw [twelve]
      have parts_ : ∀ m' : Mem w, (∀ j, 32 ≤ j → m'.read j = m.read j) →
          (List.range ps.length).map (partAt m') = ps := by
        intro m' same
        rw [show partAt m' = partAt m from funext (partAt_same same)]
        exact read.all
      by_cases l : a.length = 0
      · rw [ite_eq_left l]
        have l' : a.length.toNat = 0 := by rw [l]; rfl
        simp only [Spec.Loader.table, ite_eq_left l']
        refine ⟨?_, cur ▸ Sane.zero _, fun _ => cur, by simpa using p, r⟩
        unfold outcome
        rw [ite_eq_left (by simpa using z), cur]
        simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          Nat.reduceEqDiff, ite_false, ite_true]
        rw [c1, parts_ _ fun j hj => by rw [Mem.read_put]; exact ite_eq_right (by
          simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega), e]
      · rw [ite_eq_right l]
        have l' : a.length.toNat ≠ 0 := fun x => l (UInt64.toNat_inj.mp (x.trans rfl))
        simp only [Spec.Loader.table, ite_eq_right l']
        have t12 := read.table
        cases pl : Spec.Loader.place ps a.address.toNat a.length.toNat with
        | none =>
          rw [pl] at t12
          rw [ite_eq_left (UInt64.toNat_inj.mp (t12.trans rfl))]
          exact refused (why := .malformed) rfl cur (by simpa using p) r
        | some at_ =>
          rw [pl] at t12
          have t12 : (m.read 12).toNat = at_ + 1 := t12
          have ne : m.read 12 ≠ 0 := fun x => by rw [x] at t12; simp at t12
          rw [ite_eq_right ne]
          obtain ⟨s1, s2, s3⟩ := a.small
          obtain ⟨p1, p2⟩ := Spec.Loader.place_ok
            (fun q hq => ⟨(laid.each q hq).1, (laid.each q hq).2.1⟩) pl
          have less : (m.read 12 - 1).toNat = at_ := by
            rw [UInt64.toNat_sub_of_le _ _ (by
              rw [UInt64.le_iff_toNat_le, t12]; simp), t12]; simp
          have sum : (m.read 12 - 1 + a.length).toNat = at_ + a.length.toNat := by
            rw [UInt64.toNat_add, less]; omega
          have nine : (m.read 9).toNat = 0 := congrArg Cursor.page c
          have cur : cursor (put (put (put (put m 5 (count + 1)) 6 (m.read 12 - 1)) 7
              (m.read 12 - 1)) 8 (m.read 12 - 1 + a.length)) =
              ⟨at_, at_, at_ + a.length.toNat, 0⟩ := by simp [cursor, less, sum, nine]
          refine ⟨?_, cur ▸ ⟨Nat.le_refl _, Nat.le_add_right .., by simp, p1, by
            simp only; omega, by simp⟩, fun x => absurd (by simpa using z) x, by simpa using p, r⟩
          unfold outcome
          rw [ite_eq_left (by simpa using z), cur]
          simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
            Nat.reduceEqDiff, ite_false, ite_true]
          rw [c1, parts_ _ fun j hj => by
            simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
            repeat rw [ite_eq_right (by omega)], e]
    · rw [ite_eq_right ok, ite_eq_right fun x => ok (both.mpr x)]
      exact refused (why := .malformed) rfl c p r

theorem clear_did (m : Mem w) : cursor (clear m) = ⟨0, 0, 0, 0⟩ ∧ (clear m).read 0 = 0 ∧
    (clear m).read 1 = 0 ∧ (clear m).read 10 = 0 ∧ (clear m).read 11 = 0 ∧ (clear m).read 12 = 0 ∧
    (clear m).rounds = m.rounds := by
  refine ⟨by simp [cursor, clear], ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> simp [clear]

theorem body_did {optional table count size headers : UInt64} (m0 : Mem w)
    (ho : optional.toNat < 2 ^ 33) (small : table.toNat < 2 ^ 34) (few : count.toNat < 65536)
    (hz : size.toNat < 2 ^ 32) (hh : headers.toNat < 2 ^ 32) (fits : count.toNat + 1 ≤ room w)
    (h0 : headers.toNat ≤ t.view.size)
    (h1 : Spec.Loader.up headers.toNat ≤ Spec.Loader.up size.toNat)
    (c : cursor m = ⟨0, 0, 0, 0⟩) (z : m.read 0 = 0) (z10 : m.read 10 = 0) (z11 : m.read 11 = 0) (z12 : m.read 12 = 0)
    (r : m.rounds = m0.rounds) :
    Opened m0 (body t optional table count size headers m) t.view.size (do
      let parts ← Spec.Loader.parts t.view headers.toNat table.toNat
        (Spec.Loader.up size.toNat) count.toNat
      if t.view.little (optional.toNat + 16) 4 % 4 = 0 ∧
          parts.any (·.runs (t.view.little (optional.toNat + 16) 4)) then
        let relocations ← Spec.Loader.table parts
          (if 5 < t.view.little (optional.toNat + 108) 4 then
            t.view.little (optional.toNat + 152) 4 else 0)
          (if 5 < t.view.little (optional.toNat + 108) 4 then
            t.view.little (optional.toNat + 156) 4 else 0)
        .ok ⟨Spec.Loader.up size.toNat, t.view.little (optional.toNat + 16) 4,
          t.view.little (optional.toNat + 24) 4 +
            2 ^ 32 * t.view.little (optional.toNat + 28) 4,
          t.view.little (optional.toNat + 68) 2,
          Spec.Loader.up (t.view.little (optional.toNat + 32) 4), parts, relocations⟩
      else .error .malformed) := by
  have off : ∀ k : UInt64, k.toNat < 256 → (optional + k).toNat = optional.toNat + k.toNat := by
    intro k hk; rw [UInt64.toNat_add]; omega
  have num : ∀ k : UInt64, k.toNat < 256 → (load t (optional + k)).toNat =
      t.view.little (optional.toNat + k.toNat) 4 ∧ (load t (optional + k)).toNat < 2 ^ 32 := by
    intro k hk
    have := off k hk
    rw [load_eq t _ (by omega), this]
    exact ⟨rfl, little_lt _ 4 _⟩
  have n16 := num 16 (by decide)
  have n24 := num 24 (by decide)
  have n28 := num 28 (by decide)
  have n32 := num 32 (by decide)
  have n108 := num 108 (by decide)
  have n152 := num 152 (by decide)
  have n156 := num 156 (by decide)
  have o68 := off 68 (by decide)
  have n68 := half_eq t (optional + 68) (by rw [o68]; simp; omega)
  rw [o68] at n68
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at n16 n24 n28 n32 n108 n152 n156 n68
  have slot0 : 0 < slots w := by rw [slot_lt m]; simp; omega
  unfold body
  rw [dite_eq_left slot0]
  dsimp only
  generalize load t (optional + 16) = entry at n16
  generalize load t (optional + 24) = low at n24
  generalize load t (optional + 28) = high at n28
  generalize load t (optional + 32) = align at n32
  generalize load t (optional + 108) = many at n108
  generalize load t (optional + 152) = address at n152
  generalize load t (optional + 156) = length at n156
  generalize t.half (optional + 68) = subsystem at n68
  rw [← n16.1, ← n24.1, ← n28.1, ← n32.1, ← n108.1, ← n152.1, ← n156.1, ← n68]
  have five : (5 < many) ↔ 5 < many.toNat := by
    rw [UInt64.lt_iff_toNat_lt]; exact Iff.rfl
  have ea : (if 5 < many.toNat then address.toNat else 0) =
      (if 5 < many then address else 0).toNat := by
    simp only [five]; split <;> rfl
  have el : (if 5 < many.toNat then length.toNat else 0) =
      (if 5 < many then length else 0).toNat := by
    simp only [five]; split <;> rfl
  rw [ea, el]
  have a1 : (if 5 < many then address else 0).toNat < 2 ^ 32 := by
    split; exact n152.2; decide
  have a2 : (if 5 < many then length else 0).toNat < 2 ^ 32 := by
    split; exact n156.2; decide
  generalize (if 5 < many then address else 0) = address at a1
  generalize (if 5 < many then length else 0) = length at a2
  let a : Asked := ⟨entry, address, length, n16.2, a1, a2⟩
  have hu := up_eq hz
  have hu' := up_eq hh
  have hu2 := up_eq n32.2
  have b : (low + 4294967296 * high).toNat = low.toNat + 2 ^ 32 * high.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    omega
  rw [← b, ← hu, ← hu2]
  rw [← hu] at h1
  have most : (up size).toNat ≤ 2 ^ 20 := by rw [hu, Spec.Loader.up]; omega
  generalize hm : put (put (put (put (put m 1 (up size)) 2 entry) 3 (low + 4294967296 * high)) 4
    subsystem) 14 (up align) = m1
  have k1 : m1.read 1 = up size := by simp [← hm]
  have k2 : m1.read 2 = entry := by simp [← hm]
  have k3 : m1.read 3 = low + 4294967296 * high := by simp [← hm]
  have k4 : m1.read 4 = subsystem := by simp [← hm]
  have k14 : m1.read 14 = up align := by simp [← hm]
  have k0 : m1.read 0 = 0 := by simpa [← hm] using z
  have c1 : cursor m1 = ⟨0, 0, 0, 0⟩ := by rw [← c]; simp [← hm, cursor]
  have r1 : m1.rounds = m0.rounds := by rw [← hm]; exact r
  obtain ⟨read, kept, zero, rounds⟩ := add_did (h := slot0) (m := m1) a (ps := [])
    ⟨fun i h => absurd h (Nat.not_lt_zero i), by simp [Spec.Loader.stop, ← hm, z10],
      by simpa [← hm] using z11, by simp [← hm, z12, Spec.Loader.place]⟩
    (i := 0) (place := 0) (held := headers) (first := 0) (pages := up headers) (access := 0) rfl
    (p := ⟨⟨0, headers.toNat⟩, 0, Spec.Loader.up headers.toNat, .constants⟩)
    ⟨by simp, hh, by simp, by simp only [Spec.Loader.up]; omega⟩ rfl rfl rfl hu' (by decide) rfl
  generalize add m1 0 0 headers 0 (up headers) 0 a.entry a.address a.length slot0 = m2
    at read kept zero rounds
  have p2 : m2.read 1 = up size := (kept 1 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans k1
  obtain ⟨listed, kept', rounds'⟩ := sections_did (m := m2) t a (table := table) (count := count)
    (headers := headers) small few fits (by rw [p2]; exact most) h0 (by rw [p2]; exact h1)
    ⟨read, zero.trans k0⟩
  have good := fun ps => Spec.Loader.parts_ok (file := t.view) (headers := headers.toNat)
    (at0 := table.toNat) (pages := (m2.read 1).toNat) h0 (by rw [p2]; exact h1)
    (count := count.toNat) (ps := ps)
  have k := kept.trans kept'
  generalize sections t table count a.entry a.address a.length m2 = m3 at listed kept' rounds' k
  have q : ∀ j < 32, j ≠ 0 → j ≠ 10 → j ≠ 11 → j ≠ 12 → m3.read j = m1.read j := k
  have q1 := q 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := q 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have q3 := q 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have q4 := q 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have q14 := q 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have c3 : cursor m3 = ⟨0, 0, 0, 0⟩ := by
    rw [← c1]
    unfold cursor
    rw [q 6 (by decide) (by decide) (by decide) (by decide) (by decide),
      q 7 (by decide) (by decide) (by decide) (by decide) (by decide),
      q 8 (by decide) (by decide) (by decide) (by decide) (by decide),
      q 9 (by decide) (by decide) (by decide) (by decide) (by decide)]
  have := settle_did (m0 := m0) a listed good few c3 (by rw [q1, k1]; exact most) (q2.trans k2)
    (by omega)
  rw [q1, q3, q4, q14, k1, k3, k4, k14, p2] at this
  exact this

theorem open_did (m : Mem w) : Opened m (openProgram t m) t.view.size
    (Spec.Loader.opened (room w) t.view) := by
  obtain ⟨c, z, z1, z10, z11, z12, r⟩ := clear_did m
  unfold openProgram Spec.Loader.opened
  dsimp only
  have s60 := load_eq t 60 (by decide)
  have l60 := load_lt t 60 (by decide)
  generalize load t 60 = signature at s60 l60
  have p4 : (signature + 4).toNat = signature.toNat + 4 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have p6 : (signature + 6).toNat = signature.toNat + 6 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have p20 : (signature + 20).toNat = signature.toNat + 20 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have p22 : (signature + 22).toNat = signature.toNat + 22 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have p24 : (signature + 24).toNat = signature.toNat + 24 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have h0 := half_eq t 0 (by decide)
  have hs := load_eq t signature (by omega)
  have h4 := half_eq t (signature + 4) (by omega)
  have h6 := half_eq t (signature + 6) (by omega)
  have h20 := half_eq t (signature + 20) (by omega)
  have h22 := half_eq t (signature + 22) (by omega)
  have l6 := half_lt t (signature + 6) (by omega)
  have l20 := half_lt t (signature + 20) (by omega)
  rw [show (60 : UInt64).toNat = 0x3c from rfl] at s60
  rw [show (0 : UInt64).toNat = 0 from rfl] at h0
  rw [p4] at h4
  rw [p6] at h6
  rw [p20] at h20
  rw [p22] at h22
  rw [← s60, ← p24]
  have lo : (signature + 24).toNat < 2 ^ 32 + 24 := by omega
  generalize signature + 24 = optional at lo
  have o56 : (optional + 56).toNat = optional.toNat + 56 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have o60 : (optional + 60).toNat = optional.toNat + 60 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have o68 : (optional + 68).toNat = optional.toNat + 68 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have o108 : (optional + 108).toNat = optional.toNat + 108 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have ho := half_eq t optional (by omega)
  have h56 := load_eq t (optional + 56) (by omega)
  have h60 := load_eq t (optional + 60) (by omega)
  have h68 := half_eq t (optional + 68) (by omega)
  have h108 := load_eq t (optional + 108) (by omega)
  have l56 := load_lt t (optional + 56) (by omega)
  have l60 := load_lt t (optional + 60) (by omega)
  rw [o56] at h56
  rw [o60] at h60
  rw [o68] at h68
  rw [o108] at h108
  generalize load t (optional + 56) = size at h56 l56
  generalize load t (optional + 60) = headers at h60 l60
  generalize t.half (optional + 68) = subsystem at h68
  generalize load t (optional + 108) = many at h108
  generalize t.half (signature + 6) = count at h6 l6
  generalize t.half (signature + 20) = optionalSize at h20 l20
  generalize t.half (signature + 22) = flags at h22
  generalize t.half (signature + 4) = machine at h4
  generalize t.half optional = magic at ho
  generalize load t signature = pe at hs
  generalize t.half 0 = mz at h0
  have lt : (optional + optionalSize).toNat = optional.toNat + optionalSize.toNat := by
    rw [UInt64.toNat_add]; omega
  have ls : (optional + optionalSize + 40 * count).toNat =
      optional.toNat + optionalSize.toNat + 40 * count.toNat := by
    rw [UInt64.toNat_add, lt]
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have foreign : (mz ≠ 0x5a4d ∨ pe ≠ 0x4550 ∨ machine ≠ 0xaa64 ∨ magic ≠ 0x20b ∨ flags % 2 = 1 ∨
      (subsystem ≠ 10 ∧ subsystem ≠ 11)) ↔ (mz.toNat ≠ 0x5a4d ∨ pe.toNat ≠ 0x4550 ∨
      machine.toNat ≠ 0xaa64 ∨ magic.toNat ≠ 0x20b ∨ flags.toNat % 2 = 1 ∨
      (subsystem.toNat ≠ 10 ∧ subsystem.toNat ≠ 11)) := by
    simp only [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
  have malformed : (optionalSize < 112 ∨ (5 < many ∧ optionalSize < 160) ∨
      headers < optional + optionalSize + 40 * count ∨ n < headers ∨ up size < up headers) ↔
      (optionalSize.toNat < 112 ∨ (5 < many.toNat ∧ optionalSize.toNat < 160) ∨
      headers.toNat < optional.toNat + optionalSize.toNat + 40 * count.toNat ∨
      t.view.size < headers.toNat ∨
      Spec.Loader.up size.toNat < Spec.Loader.up headers.toNat) := by
    simp only [UInt64.lt_iff_toNat_lt, ls, up_eq l56, up_eq l60]
    exact Iff.rfl
  have over : slots w < count + 1 ↔ room w < count.toNat + 1 := by
    rw [UInt64.lt_iff_toNat_lt, slots_eq m]
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [← h0, ← hs, ← h4, ← h6, ← h20, ← h22, ← ho, ← h56, ← h60, ← h68, ← h108]
  by_cases c0 : mz ≠ 0x5a4d ∨ pe ≠ 0x4550 ∨ machine ≠ 0xaa64 ∨ magic ≠ 0x20b ∨ flags % 2 = 1 ∨
      (subsystem ≠ 10 ∧ subsystem ≠ 11)
  · rw [ite_eq_left c0, ite_eq_left (foreign.mp c0)]
    exact refused (why := .foreign) rfl c (by simp [z1]) (by omega)
  rw [ite_eq_right c0, ite_eq_right fun x => c0 (foreign.mpr x)]
  by_cases c1 : optionalSize < 112 ∨ (5 < many ∧ optionalSize < 160) ∨
      headers < optional + optionalSize + 40 * count ∨ n < headers ∨ up size < up headers
  · rw [ite_eq_left c1, ite_eq_left (malformed.mp c1)]
    exact refused (why := .malformed) rfl c (by simp [z1]) (by omega)
  rw [ite_eq_right c1, ite_eq_right fun x => c1 (malformed.mpr x)]
  have ok := (not_congr malformed).mp c1
  simp only [not_or, Nat.not_lt] at ok
  by_cases c2 : slots w < count + 1
  · rw [ite_eq_left c2, ite_eq_left (over.mp c2)]
    exact refused (why := .tooMany) rfl c (by simp [z1]) (by omega)
  rw [ite_eq_right c2, ite_eq_right fun x => c2 (over.mpr x)]
  have fits := (not_congr over).mp c2
  have := body_did t (m := clear m) (optional := optional) (table := optional + optionalSize)
    (count := count) (size := size) (headers := headers) m (by omega) (by omega) l6 l56 l60
    (by omega) ok.2.2.2.1 ok.2.2.2.2 c z z10 z11 z12 r
  rw [lt, ← h68, ← h108] at this
  exact this

end LeanBoot.Core.Loader

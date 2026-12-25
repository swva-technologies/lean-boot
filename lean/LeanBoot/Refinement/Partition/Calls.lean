-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Partition.Entries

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

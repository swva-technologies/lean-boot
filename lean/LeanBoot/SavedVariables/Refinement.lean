-- SPDX-License-Identifier: MIT
import LeanBoot.Crc32.Refinement
import LeanBoot.HashList.Refinement
import LeanBoot.SavedVariables.Impl
import LeanBoot.SavedVariables.Spec
import LeanBoot.Variables.Refinement

/-!
# Variables on a disk: words and their bytes
-/

namespace LeanBoot.Core.SavedVariables

open LeanBoot.Spec.Variables
open LeanBoot.Spec.SavedVariables (bytesIn covered image first decode)
open LeanBoot.Core.Variables
open Mem (word put)

variable {n w : UInt64} {m m' : Mem w} {p : UInt64} {e : Entry}

theorem bytesIn_cons (x : UInt64) (l : List UInt64) :
    bytesIn (x :: l) = ((List.range 8).map fun k => .ofNat (byteOf x k)) ++ bytesIn l := by
  unfold bytesIn byteOf
  rw [List.flatMap_cons]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [← UInt8.toNat_inj]; simp

@[simp] theorem bytesIn_length (l : List UInt64) : (bytesIn l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [bytesIn_cons, List.length_append, ih]; simp; omega

theorem byteOf_lt (x : UInt64) (k : Nat) : byteOf x k < 256 := Nat.mod_lt _ (by decide)

/-- Byte `i` of some words. -/
theorem bytesIn_at : ∀ (l : List UInt64) (i : Nat),
    byteAt (bytesIn l) i = byteOf (l.getD (i / 8) 0) (i % 8) := by
  intro l
  induction l with
  | nil => intro i; simp [byteAt, byteOf, bytesIn]
  | cons x l ih =>
    intro i
    rw [bytesIn_cons]
    unfold byteAt
    by_cases c : i < 8
    · have h0 : i / 8 = 0 := by omega
      have h1 : i % 8 = i := by omega
      have lt := byteOf_lt x i
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using c), h0, h1]
      simp [c]; omega
    · have := ih (i - 8)
      unfold byteAt at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rw [← List.getD_eq_getElem?_getD, this, show i / 8 = (i - 8) / 8 + 1 by omega,
        show i % 8 = (i - 8) % 8 by omega]
      simp

/-- A word is its bytes. -/
theorem digits_byteOf (x : UInt64) : UInt64.ofNat (digits (byteOf x)) = x := by
  have lt := x.toNat_lt
  rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (digits_lt (byteOf_lt x))]
  unfold digits byteOf
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

theorem digits_congr {f g : Nat → Nat} (h : ∀ k < 8, f k = g k) : digits f = digits g := by
  unfold digits
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide)]

theorem byteAt_take (l : List UInt8) (k i : Nat) : byteAt (l.take k) i = if i < k then byteAt l i else 0 := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_take]
  split <;> simp [List.getD_eq_getElem?_getD]

/-- Words that have zeros behind so many bytes are the words of these bytes. -/
theorem packed_bytesIn (l : List UInt64) {k j : Nat} (h : ∀ i, k ≤ i → i / 8 = j → byteOf (l.getD j 0) (i % 8) = 0) :
    packed ((bytesIn l).take k) j = l.getD j 0 := by
  unfold packed
  rw [← digits_byteOf (l.getD j 0)]
  congr 1
  refine digits_congr fun i hi => ?_
  rw [byteAt_take, bytesIn_at, show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]
  split
  · rfl
  · have := h (8 * j + i) (by omega) (by omega)
    rw [show (8 * j + i) % 8 = i by omega] at this
    exact this.symm

/-- The bytes come back from their words. -/
theorem bytesIn_pack (l : List UInt8) (rest : List UInt64) : (bytesIn (pack l ++ rest)).take l.length = l := by
  have len : l.length ≤ 8 * wordsFor l.length := by unfold wordsFor; omega
  refine byteAt_eq (by simp; omega) fun i hi => ?_
  have hi : i < l.length := by simp at hi; omega
  have q : i / 8 < wordsFor l.length := by unfold wordsFor; omega
  rw [byteAt_take, ite_eq_left hi, bytesIn_at, ← byteOf_packed l i]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using q)]
  simp [pack, q]

/-! ## Variables that some words are -/

theorem encode_split (e : Entry) : encode e =
    e.vendor.1 :: e.vendor.2 :: .ofNat e.name.length :: .ofNat e.data.length :: e.attributes ::
      (pack e.name ++ pack e.data) := rfl

theorem first_encode (rest : List UInt64) (hn : e.name.length < 2 ^ 64) (hd : e.data.length < 2 ^ 64) :
    first (encode e ++ rest) = e := by
  have d1 : (encode e ++ rest).drop 5 = pack e.name ++ (pack e.data ++ rest) := by
    rw [encode_split]; simp
  have d2 : (encode e ++ rest).drop (5 + wordsFor e.name.length) = pack e.data ++ rest := by
    rw [← List.drop_drop, d1, List.drop_left' (pack_length _)]
  have l1 : ((encode e ++ rest).getD 2 0).toNat = e.name.length := by
    rw [encode_split]; exact ofNat_nat hn
  have l2 : ((encode e ++ rest).getD 3 0).toNat = e.data.length := by
    rw [encode_split]; exact ofNat_nat hd
  unfold first
  rw [l1, l2, d1, d2, bytesIn_pack, bytesIn_pack, encode_split]
  rfl

theorem decode_some : ∀ {k : Nat} {words : List UInt64} {l : List Entry}, decode k words = some l →
    words = encodeAll l := by
  intro k
  induction k with
  | zero =>
    intro words l h
    cases words with
    | nil => cases h; rfl
    | cons => cases h
  | succ k ih =>
    intro words l h
    cases words with
    | nil => cases h; rfl
    | cons x words =>
      unfold decode at h
      dsimp only at h
      split at h
      next c =>
        obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [encodeAll_cons, c, ← ih h1, List.take_append_drop]
      next => cases h

theorem decode_encode : ∀ {l : List Entry} {k : Nat}, l.length ≤ k → total l < 2 ^ 60 →
    decode k (encodeAll l) = some l := by
  intro l
  induction l with
  | nil => intro k _ _; cases k <;> rfl
  | cons e l ih =>
    intro k hk ht
    rw [total_cons] at ht
    have small : e.name.length < 2 ^ 64 ∧ e.data.length < 2 ^ 64 := by
      unfold Entry.size wordsFor at ht; omega
    cases k with
    | zero => cases hk
    | succ k =>
      have f := first_encode (e := e) (encodeAll l) small.1 small.2
      have ne : ∃ x xs, encodeAll (e :: l) = x :: xs := ⟨_, _, by rw [encodeAll_cons, encode_split]; rfl⟩
      obtain ⟨x, xs, hx⟩ := ne
      rw [hx]
      unfold decode
      dsimp only
      rw [← hx, encodeAll_cons, f, List.take_left' (encode_length e), ite_eq_left rfl,
        List.drop_left' (encode_length e), ih (Nat.le_of_succ_le_succ hk) (by omega)]
      rfl

/-! ## The checksum -/

theorem eat_eq (c : UInt32) (x at_ : UInt64) (k : Nat) (h : at_.toNat = k * 8) (hk : k < 8) :
    eat c.toUInt64 x at_ = (Spec.Crc32.step c (.ofNat (byteOf x k))).toUInt64 := by
  unfold eat
  rw [← Crc32.step_eq]
  congr 1
  have lt := byteOf_lt x k
  have a : (UInt8.ofNat (byteOf x k)).toNat = byteOf x k := by simp; omega
  have b : (x >>> at_).toNat = x.toNat / 2 ^ (k * 8) := by
    rw [UInt64.toNat_shiftRight, h, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rw [a, ← UInt64.toNat_inj, UInt64.toNat_mod, b, ofNat_nat (by omega)]
  rfl

theorem eatWord_eq (c : UInt32) (x : UInt64) : eatWord c.toUInt64 x =
    (((List.range 8).map fun k => UInt8.ofNat (byteOf x k)).foldl Spec.Crc32.step c).toUInt64 := by
  unfold eatWord
  rw [eat_eq _ _ _ 0 (by decide) (by decide), eat_eq _ _ _ 1 (by decide) (by decide),
    eat_eq _ _ _ 2 (by decide) (by decide), eat_eq _ _ _ 3 (by decide) (by decide),
    eat_eq _ _ _ 4 (by decide) (by decide), eat_eq _ _ _ 5 (by decide) (by decide),
    eat_eq _ _ _ 6 (by decide) (by decide), eat_eq _ _ _ 7 (by decide) (by decide)]
  rfl

theorem bytesIn_append (a b : List UInt64) : bytesIn (a ++ b) = bytesIn a ++ bytesIn b := by
  simp [bytesIn]

theorem cell_eq {i : UInt64} (h : i.toNat < w.toNat) : cell m i = m.read i.toNat := by
  unfold cell
  rw [dite_eq_left (UInt64.lt_iff_toNat_lt.mpr h), Mem.get_eq]

/-- The words from 30 on, so many. -/
noncomputable def tail (m : Mem w) (count : Nat) : List UInt64 := (List.range count).map fun i => m.read (30 + i)

theorem sum_did {count : UInt64} (h : 30 + count.toNat ≤ w.toNat) :
    (∀ j, j ≠ 5 → (sum count m).read j = m.read j) ∧
      (sum count m).read 5 = Spec.SavedVariables.sum (tail m count.toNat) ∧
      (sum count m).rounds = m.rounds + count.toNat := by
  have lt := w.toNat_lt
  have five : (5 : UInt64).toNat = 5 := rfl
  have l := loop_rule (w := w)
    (round := fun i m => .again (i + 1) (put m 5 (eatWord (word m 5) (cell m (30 + i)))))
    (P := fun left i m' => i.toNat + left = count.toNat ∧ m'.rounds = m.rounds + i.toNat ∧
      (∀ j, j ≠ 5 → m'.read j = m.read j) ∧
      m'.read 5 = ((bytesIn (tail m i.toNat)).foldl Spec.Crc32.step 0xffffffff).toUInt64)
    (Q := fun m' => m'.rounds = m.rounds + count.toNat ∧ (∀ j, j ≠ 5 → m'.read j = m.read j) ∧
      m'.read 5 = ((bytesIn (tail m count.toNat)).foldl Spec.Crc32.step 0xffffffff).toUInt64)
    (most := count) (x := 0) (m := put m 5 0xffffffff)
    (fun left i m' ⟨h1, h2, h3, h4⟩ => by
      have e : (i + 1).toNat = i.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
      have c30 : (30 : UInt64).toNat = 30 := rfl
      have a : (30 + i).toNat = 30 + i.toNat := plus (by rw [c30]; omega)
      refine ⟨by omega, by rw [Mem.rounds_put, Mem.rounds_tick]; omega, fun j hj => ?_, ?_⟩
      · rw [Mem.read_put]; exact (ite_eq_right hj).trans (h3 j hj)
      · have t : tail m (i.toNat + 1) = tail m i.toNat ++ [m.read (30 + i.toNat)] := by
          simp [tail, List.range_succ]
        rw [Mem.read_put, ite_eq_left (by rfl), Mem.word_eq, Mem.read_tick, five, h4,
          cell_eq (by rw [a]; omega), a, Mem.read_tick, h3 _ (by omega), eatWord_eq, e, t, bytesIn_append,
          List.foldl_append, bytesIn_cons, List.foldl_append]
        rfl)
    (fun i m' ⟨h1, h2, h3, h4⟩ => by
      have e : i.toNat = count.toNat := h1
      rw [e] at h2 h4
      exact ⟨h2, h3, h4⟩)
    ⟨Nat.zero_add _, rfl, fun j hj => by rw [Mem.read_put]; exact ite_eq_right hj, by
      rw [Mem.read_put, ite_eq_left (by rfl)]; rfl⟩
  unfold sum
  refine ⟨fun j hj => ?_, ?_, l.1⟩
  · rw [Mem.read_put]; exact (ite_eq_right hj).trans (l.2.1 j hj)
  · rw [Mem.read_put, ite_eq_left (by rfl), Mem.word_eq, five, l.2.2, Crc32.flip_eq]
    rfl

end LeanBoot.Core.SavedVariables

/-!
# Variables on a disk: making a copy and looking at one
-/

namespace LeanBoot.Core.SavedVariables

open LeanBoot.Spec.Variables
open LeanBoot.Spec.SavedVariables (bytesIn covered image first decode)
open LeanBoot.Core.Variables
open Mem (word put)

variable {n w : UInt64} {m m' : Mem w} {p used : UInt64} {e : Entry}

/-- The words from 29 on, as they are on a disk. -/
noncomputable def shown (m : Mem w) : LeanBoot.SavedVariables.Copy := fun i => m.read (29 + i)

theorem read_put_ne {i v : UInt64} {h : i.toNat < 32} {j : Nat} (ne : j ≠ i.toNat) :
    (m.put i v h).read j = m.read j := by rw [Mem.read_put]; exact ite_eq_right ne

theorem read_put_eq {i v : UInt64} {h : i.toNat < 32} : (m.put i v h).read i.toNat = v := by
  rw [Mem.read_put]; exact ite_eq_left rfl

theorem tail_covered {number : UInt64} {l : List Entry} (h30 : m.read 30 = number)
    (h31 : m.read 31 = .ofNat (total l)) (h : Holds m 0 (encodeAll l)) :
    tail m (total l + 2) = covered number l := by
  refine List.ext_getElem (by simp [tail, covered]) fun i h1 h2 => ?_
  simp only [tail, List.getElem_map, List.getElem_range]
  match i with
  | 0 => exact h30
  | 1 => exact h31
  | i + 2 =>
    have : i < (encodeAll l).length := by simp [covered] at h2; simpa using h2
    have := h i this
    simp only [covered, List.getElem_cons_succ]
    rw [← this]; congr 1; omega

theorem stamp_did {l : List Entry} (h : In m l) (number : UInt64) :
    LeanBoot.SavedVariables.Starts (shown (stamp w number m)) (image number l) ∧
      (stamp w number m).read 2 = m.read 2 ∧ (stamp w number m).read 31 = m.read 2 ∧
      (∀ j, 32 ≤ j → (stamp w number m).read j = m.read j) ∧
      (stamp w number m).rounds ≤ m.rounds + (total l + 2) := by
  have fits := h.fits
  have lt := w.toNat_lt
  have big := m.room
  unfold room at fits
  have two : (2 : UInt64).toNat = 2 := rfl
  have c : (word m 2 + 2).toNat = total l + 2 := by
    rw [Mem.word_eq, plus (by rw [two, h.used]; omega), two, h.used]
  have s := sum_did (m := put (put m 30 number) 31 (word m 2)) (count := word m 2 + 2) (by rw [c]; omega)
  obtain ⟨keep, five, rounds⟩ := s
  rw [c] at five rounds
  have a31 : (put (put m 30 number) 31 (word m 2)).read 31 = m.read 2 := read_put_eq.trans (Mem.word_eq ..)
  have a30 : (put (put m 30 number) 31 (word m 2)).read 30 = number := (read_put_ne (by decide)).trans read_put_eq
  have far : ∀ j, j ≠ 30 → j ≠ 31 → (put (put m 30 number) 31 (word m 2)).read j = m.read j :=
    fun j h1 h2 => (read_put_ne h2).trans (read_put_ne h1)
  have hh : Holds (put (put m 30 number) 31 (word m 2)) 0 (encodeAll l) :=
    h.holds.same fun j _ _ => far _ (by omega) (by omega)
  have u : m.read 2 = .ofNat (total l) := by rw [← h.used]; simp
  have cov := tail_covered a30 (a31.trans u) hh
  rw [cov] at five
  have all : ∀ j, j ≠ 5 → j ≠ 29 → (stamp w number m).read j = (put (put m 30 number) 31 (word m 2)).read j :=
    fun j h1 h2 => (read_put_ne (h := by decide) h2).trans (keep j h1)
  refine ⟨fun i hi => ?_, (all 2 (by decide) (by decide)).trans (far 2 (by decide) (by decide)),
    (all 31 (by decide) (by decide)).trans a31,
    fun j hj => (all j (by omega) (by omega)).trans (far j (by omega) (by omega)), Nat.le_of_eq rounds⟩
  cases i with
  | zero => exact (read_put_eq (h := by decide)).trans ((Mem.word_eq ..).trans five)
  | succ i =>
    have hi' : i < (covered number l).length := by simpa [image] using hi
    have t : (tail (put (put m 30 number) 31 (word m 2)) (total l + 2))[i]'(by rw [cov]; exact hi') =
        (covered number l)[i] := by simp only [cov]
    show (stamp w number m).read (29 + (i + 1)) = (covered number l)[i]
    rw [← t, all _ (by omega) (by omega)]
    simp only [tail, List.getElem_map, List.getElem_range]
    congr 1; omega

/-! ## Whether there is a whole variable -/

theorem shifted (x : UInt64) {b : UInt64} (h : b.toNat < 8) : x >>> (b * 8) = 0 ↔ x.toNat / 2 ^ (b.toNat * 8) = 0 := by
  have e : (b * 8).toNat = b.toNat * 8 := by
    rw [UInt64.toNat_mul]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  rw [← UInt64.toNat_inj, UInt64.toNat_shiftRight, e, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rfl

/-- A word is below a power of 256 exactly if its higher bytes are zeros. -/
theorem high_zero (x : UInt64) {b : Nat} (h : b < 8) :
    x.toNat / 2 ^ (b * 8) = 0 ↔ ∀ k, b ≤ k → k < 8 → byteOf x k = 0 := by
  have lt := x.toNat_lt
  constructor
  · intro z k h1 h2
    have : x.toNat < 2 ^ (b * 8) := by
      rcases (Nat.div_eq_zero_iff).mp z with q | q
      · exact absurd q (by have := Nat.two_pow_pos (b * 8); omega)
      · exact q
    have p := Nat.pow_le_pow_right (n := 2) (by decide) (show b * 8 ≤ k * 8 by omega)
    unfold byteOf
    rw [Nat.div_eq_of_lt (by omega)]
  · intro z
    have h7 := fun a => z 7 a (by decide); have h6 := fun a => z 6 a (by decide)
    have h5 := fun a => z 5 a (by decide); have h4 := fun a => z 4 a (by decide)
    have h3 := fun a => z 3 a (by decide); have h2 := fun a => z 2 a (by decide)
    have h1 := fun a => z 1 a (by decide); have h0 := fun a => z 0 a (by decide)
    unfold byteOf at *
    simp only [Nat.reduceMul, Nat.reducePow] at *
    match b, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceLeDiff, forall_const, false_implies] at *; omega

/-- The bytes that some words from place `q` on hold. -/
noncomputable def bytesAt (m : Mem w) (q bytes : Nat) : List UInt8 :=
  (List.range bytes).map fun i => .ofNat (byteOf (m.read (32 + q + i / 8)) (i % 8))

@[simp] theorem bytesAt_length (q bytes : Nat) : (bytesAt m q bytes).length = bytes := by simp [bytesAt]

theorem bytesAt_at (q bytes i : Nat) :
    byteAt (bytesAt m q bytes) i = if i < bytes then byteOf (m.read (32 + q + i / 8)) (i % 8) else 0 := by
  have lt := byteOf_lt (m.read (32 + q + i / 8)) (i % 8)
  unfold byteAt bytesAt
  by_cases c : i < bytes
  · simp [List.getD_eq_getElem?_getD, c]; omega
  · simp [List.getD_eq_getElem?_getD, c]

/-- What `tidy` says: the words are those of their bytes. -/
theorem tidy_iff {q bytes : UInt64} (h : q.toNat + wordsFor bytes.toNat ≤ room w) :
    tidy m q bytes = true ↔
      ∀ j < wordsFor bytes.toNat, packed (bytesAt m q.toNat bytes.toNat) j = m.read (32 + q.toNat + j) := by
  have lt := room_lt w
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have md : (bytes % 8).toNat = bytes.toNat % 8 := by rw [UInt64.toNat_mod, c8]
  have dv : (bytes / 8).toNat = bytes.toNat / 8 := by rw [UInt64.toNat_div, c8]
  -- Every word but the last, if that has zeros to check, is right in any case.
  have word_ : ∀ j < wordsFor bytes.toNat, (packed (bytesAt m q.toNat bytes.toNat) j = m.read (32 + q.toNat + j) ↔
      ∀ k < 8, bytes.toNat ≤ 8 * j + k → byteOf (m.read (32 + q.toNat + j)) k = 0) := by
    intro j hj
    have b : ∀ k < 8, byteAt (bytesAt m q.toNat bytes.toNat) (8 * j + k) =
        if 8 * j + k < bytes.toNat then byteOf (m.read (32 + q.toNat + j)) k else 0 := fun k hk => by
      rw [bytesAt_at, show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega]
    constructor
    · intro e k hk hb
      have := byteOf_packed (bytesAt m q.toNat bytes.toNat) (8 * j + k)
      rw [show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega, e, b k hk,
        ite_eq_right (by omega)] at this
      exact this
    · intro z
      unfold packed
      rw [← digits_byteOf (m.read (32 + q.toNat + j))]
      congr 1
      refine digits_congr fun k hk => ?_
      rw [b k hk]
      split
      · rfl
      · exact (z k hk (by omega)).symm
  unfold tidy
  rw [decide_eq_true_iff]
  by_cases r : bytes.toNat % 8 = 0
  · refine ⟨fun _ j hj => (word_ j hj).mpr fun k hk hb => ?_, fun _ => .inl ?_⟩
    · unfold wordsFor at hj; omega
    · rw [← UInt64.toNat_inj, md, r]; rfl
  · have last : bytes.toNat / 8 < wordsFor bytes.toNat := by unfold wordsFor; omega
    have ld : load m (q + bytes / 8) = m.read (32 + q.toNat + bytes.toNat / 8) := by
      rw [load_at (by rw [dv]; omega), dv, Nat.add_assoc]
    have nz : ¬ bytes % 8 = 0 := fun h => r (by rw [← md, h]; rfl)
    rw [ld, shifted _ (by rw [md]; omega), md, high_zero _ (by omega)]
    constructor
    · intro h j hj
      refine (word_ j hj).mpr fun k hk hb => ?_
      have : j = bytes.toNat / 8 := by unfold wordsFor at hj; omega
      subst this
      exact (h.resolve_left nz) k (by omega) hk
    · intro h
      exact .inr fun k h1 h2 => (word_ _ last).mp (h _ last) k h2 (by omega)

theorem whole_iff (hu : used.toNat ≤ room w) (small : used.toNat < 2 ^ 60) (hp : p.toNat < used.toNat) :
    whole m used p = true ↔ ∃ e, Fields m p.toNat e ∧ p.toNat + e.size ≤ used.toNat := by
  have lt := room_lt w
  have left : (used - p).toNat = used.toNat - p.toNat := less (by omega)
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c2 : (2 : UInt64).toNat = 2 := rfl
  have c3 : (3 : UInt64).toNat = 3 := rfl
  have l8 : ((used - p) * 8).toNat = (used.toNat - p.toNat) * 8 := by
    rw [UInt64.toNat_mul, left, c8, Nat.mod_eq_of_lt (by omega)]
  unfold whole
  dsimp only
  rw [decide_eq_true_iff, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le,
    UInt64.le_iff_toNat_le, l8, left, five_eq]
  by_cases five : 5 ≤ used.toNat - p.toNat
  · have ln : load m (p + 2) = m.read (32 + (p.toNat + 2)) := by rw [load_at (by rw [c2]; omega), c2]
    have ld : load m (p + 3) = m.read (32 + (p.toNat + 3)) := by rw [load_at (by rw [c3]; omega), c3]
    rw [ln, ld]
    -- The sizes, once the lengths are no larger than what is left.
    have sizes : ∀ a b : UInt64, a.toNat ≤ (used.toNat - p.toNat) * 8 → b.toNat ≤ (used.toNat - p.toNat) * 8 →
        (5 + wordsOf a + wordsOf b).toNat = 5 + wordsFor a.toNat + wordsFor b.toNat ∧
        (p + 5 + wordsOf a).toNat = p.toNat + 5 + wordsFor a.toNat ∧ (p + 5).toNat = p.toNat + 5 := by
      intro a b ha hb
      have wa := wordsOf_eq (x := a) (by omega)
      have wb := wordsOf_eq (x := b) (by omega)
      have ba : wordsFor a.toNat ≤ used.toNat - p.toNat := by unfold wordsFor; omega
      have bb : wordsFor b.toNat ≤ used.toNat - p.toNat := by unfold wordsFor; omega
      have s1 := plus (a := 5) (b := wordsOf a) (by rw [five_eq, wa]; omega)
      have s2 := plus (a := p) (b := 5) (by rw [five_eq]; omega)
      refine ⟨?_, ?_, by rw [s2, five_eq]⟩
      · rw [plus (by rw [s1, wa, wb, five_eq]; omega), s1, wa, wb, five_eq]
      · rw [plus (by rw [s2, wa, five_eq]; omega), s2, wa, five_eq]
    constructor
    · rintro ⟨-, h2, h3, h4, h5, h6⟩
      obtain ⟨s1, s2, s3⟩ := sizes _ _ h2 h3
      rw [s1] at h4
      have t5 := (tidy_iff (by rw [s3]; omega)).mp h5
      have t6 := (tidy_iff (by rw [s2]; omega)).mp h6
      rw [s3] at t5
      rw [s2] at t6
      refine ⟨⟨(m.read (32 + p.toNat), m.read (32 + (p.toNat + 1))),
        bytesAt m (p.toNat + 5) (m.read (32 + (p.toNat + 2))).toNat, m.read (32 + (p.toNat + 4)),
        bytesAt m (p.toNat + 5 + wordsFor (m.read (32 + (p.toNat + 2))).toNat)
          (m.read (32 + (p.toNat + 3))).toNat⟩, ⟨rfl, rfl, by simp, by simp, rfl, fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
      · rw [bytesAt_length] at hj
        rw [t5 j hj]; congr 1; omega
      · rw [bytesAt_length] at hj
        dsimp only
        rw [bytesAt_length, t6 j hj]; congr 1; omega
      · unfold Entry.size
        simp only [bytesAt_length]
        omega
    · rintro ⟨e, f, hs⟩
      unfold Entry.size at hs
      have sn : e.name.length ≤ (used.toNat - p.toNat) * 8 := by unfold wordsFor at hs; omega
      have sd : e.data.length ≤ (used.toNat - p.toNat) * 8 := by unfold wordsFor at hs; omega
      have en : (m.read (32 + (p.toNat + 2))).toNat = e.name.length := by
        rw [f.nameLength, ofNat_nat (by omega)]
      have ed : (m.read (32 + (p.toNat + 3))).toNat = e.data.length := by
        rw [f.dataLength, ofNat_nat (by omega)]
      obtain ⟨s1, s2, s3⟩ := sizes _ _ (by rw [en]; exact sn) (by rw [ed]; exact sd)
      rw [en, ed] at s1
      rw [en] at s2
      -- The bytes are those of the variable.
      have back : ∀ (l : List UInt8) (q : Nat), (∀ j < wordsFor l.length, m.read (32 + q + j) = packed l j) →
          bytesAt m q l.length = l := by
        intro l q h
        refine byteAt_eq (bytesAt_length ..) fun i hi => ?_
        rw [bytesAt_length] at hi
        rw [bytesAt_at, ite_eq_left hi, h _ (by unfold wordsFor; omega), byteOf_packed]
      have hn : ∀ j < wordsFor e.name.length, m.read (32 + (p.toNat + 5) + j) = packed e.name j := fun j hj => by
        rw [← f.name j hj]; congr 1; omega
      have hd : ∀ j < wordsFor e.data.length,
          m.read (32 + (p.toNat + 5 + wordsFor e.name.length) + j) = packed e.data j := fun j hj => by
        rw [← f.data j hj]; congr 1; omega
      refine ⟨five, by rw [en]; exact sn, by rw [ed]; exact sd, by rw [s1]; omega,
        (tidy_iff (by rw [s3, en]; omega)).mpr ?_, (tidy_iff (by rw [s2, ed]; omega)).mpr ?_⟩
      · rw [s3, en, back _ _ hn]; exact fun j hj => (hn j hj).symm
      · rw [s2, ed, back _ _ hd]; exact fun j hj => (hd j hj).symm
  · refine ⟨fun h => absurd h.1 five, fun ⟨e, _, h⟩ => ?_⟩
    have := size_pos e; omega

end LeanBoot.Core.SavedVariables

/-!
# Variables on a disk: what the calls answer
-/

namespace LeanBoot.Core.SavedVariables

open LeanBoot.Spec.Variables
open LeanBoot.Spec.SavedVariables (bytesIn covered image first decode)
open LeanBoot.Core.Variables
open Mem (word put)

variable {n w : UInt64} {m m' : Mem w} {p used : UInt64} {e : Entry}

/-- Of two lists of variables that some words hold, the one that takes fewer words is the start of the other. -/
theorem starts_with (r : Real w) : ∀ {front l : List Entry} {q : Nat}, Holds m q (encodeAll front) →
    Holds m q (encodeAll l) → total front ≤ total l → q + total l ≤ room w → ∃ rest, l = front ++ rest := by
  intro front
  induction front with
  | nil => exact fun _ _ _ _ => ⟨_, rfl⟩
  | cons e front ih =>
    intro l q a b le fits
    cases l with
    | nil => have := size_pos e; simp at le; omega
    | cons e' l =>
      rw [encodeAll_cons, holds_append, encode_length] at a b
      simp only [total_cons] at le fits
      have lt := room_lt w
      have hq : (UInt64.ofNat q).toNat = q := ofNat_nat (by omega)
      have va : Var m (.ofNat q) e' := ⟨by rw [hq]; exact holds_encode.mp b.1, by rw [hq]; omega⟩
      have := size_pos e
      have fe := holds_encode.mp a.1
      have same : e = e' := by
        by_cases c : q + e.size ≤ room w
        · exact Var.unique r (p := .ofNat q) ⟨by rw [hq]; exact fe, by rw [hq]; omega⟩ va
        · omega
      subst same
      obtain ⟨rest, h⟩ := ih a.2 b.2 (by omega) (by omega)
      exact ⟨rest, by rw [h]; rfl⟩

theorem follow_did (r : Real w) (hu : used.toNat ≤ room w) :
    (∀ j, j ≠ 7 → (follow used m).read j = m.read j) ∧ (follow used m).rounds ≤ m.rounds + used.toNat ∧
      ((follow used m).read 7 = used ↔ ∃ l, Holds m 0 (encodeAll l) ∧ total l = used.toNat) := by
  have lt := room_lt w
  have small : used.toNat < 2 ^ 60 := by unfold Real at r; unfold room at hu; omega
  unfold follow
  refine loop_rule (P := fun left x m' => ∃ front, Holds m 0 (encodeAll front) ∧ x.toNat = total front ∧
      total front ≤ used.toNat ∧ (∀ j, j ≠ 7 → m'.read j = m.read j) ∧ m'.read 7 = x ∧
      m'.rounds + left = m.rounds + used.toNat ∧ used.toNat = front.length + left)
    (Q := fun m' => (∀ j, j ≠ 7 → m'.read j = m.read j) ∧ m'.rounds ≤ m.rounds + used.toNat ∧
      (m'.read 7 = used ↔ ∃ l, Holds m 0 (encodeAll l) ∧ total l = used.toNat)) ?_ ?_ ?_
  · rintro left x m' ⟨front, hf, hx, le, k, seven, rs, len⟩
    have same : ∀ e, Fields m'.tick x.toNat e ↔ Fields m x.toNat e := fun e => by
      rw [← holds_encode, ← holds_encode]
      exact ⟨fun h => h.same fun j _ _ => (k _ (by omega)).symm, fun h => h.same fun j _ _ => k _ (by omega)⟩
    by_cases c : x < used
    · have c' := UInt64.lt_iff_toNat_lt.mp c
      have wi := whole_iff (m := m'.tick) hu small c'
      by_cases q : whole m'.tick used x = true
      · rw [ite_eq_left ⟨c, q⟩]
        obtain ⟨e, f, hs⟩ := wi.mp q
        have v : Var m'.tick x e := ⟨f, by omega⟩
        have sz := v.size r
        have nx : (x + sizeAt m'.tick x).toNat = total front + e.size := by rw [plus (by rw [sz]; omega), sz, hx]
        refine ⟨front ++ [e], ?_, by rw [nx]; simp, by simp; omega, fun j hj => ?_, read_put_eq, ?_, ?_⟩
        · rw [encodeAll_append, holds_append, encodeAll_length]
          refine ⟨hf, ?_⟩
          rw [show encodeAll [e] = encode e by simp [encodeAll], holds_encode, Nat.zero_add, ← hx]
          exact (same e).mp f
        · exact (read_put_ne hj).trans (k j hj)
        · rw [Mem.rounds_put, Mem.rounds_tick]; omega
        · simp; omega
      · rw [ite_eq_right fun h => q h.2]
        refine ⟨k, by rw [Mem.rounds_tick]; omega, fun h => ?_, fun ⟨l, hl, tl⟩ => absurd (wi.mpr ?_) q⟩
        · exact absurd (seven.symm.trans h) (by rintro rfl; omega)
        · obtain ⟨rest, rfl⟩ := starts_with r hf hl (by omega) (by omega)
          cases rest with
          | nil => simp at tl; omega
          | cons e rest =>
            rw [encodeAll_append, encodeAll_cons, holds_append, holds_append, encodeAll_length, Nat.zero_add,
              holds_encode, ← hx] at hl
            simp only [total_append, total_cons] at tl
            exact ⟨e, (same e).mpr hl.2.1, by omega⟩
    · rw [ite_eq_right fun h => c h.1]
      have : x.toNat = used.toNat := by rw [UInt64.lt_iff_toNat_lt] at c; omega
      exact ⟨k, by rw [Mem.rounds_tick]; omega, fun _ => ⟨front, hf, by omega⟩,
        fun _ => seven.trans (UInt64.toNat_inj.mp this)⟩
  · rintro x m' ⟨front, hf, hx, le, k, seven, rs, len⟩
    have := total_length front
    exact ⟨k, by omega, fun _ => ⟨front, hf, by omega⟩,
      fun _ => seven.trans (UInt64.toNat_inj.mp (by omega))⟩
  · exact ⟨[], fun j hj => absurd hj (by simp [encodeAll]), rfl, Nat.zero_le _, fun j hj => read_put_ne hj,
      read_put_eq, by rw [Mem.rounds_put], by simp⟩

/-- What looking at a copy leaves, for the answer that the specification gives. -/
structure Checked (m m' : Mem w) (answer : Option (UInt64 × List Entry)) : Prop where
  /-- A good copy is a store, and has its number in word 30. -/
  good : ∀ number l, answer = some (number, l) → m'.read 0 = 1 ∧ m'.read 30 = number ∧ At m' ⟨l, false⟩
  /-- Another one is refused. -/
  bad : answer = none → m'.read 0 = 0
  /-- The rounds are few. -/
  rounds : m'.rounds ≤ m.rounds + (2 * room w + 2)

theorem check_did (r : Real w) (m : Mem w) :
    Checked m (check w m) (Spec.SavedVariables.read (room w) (shown m)) := by
  have lt := w.toNat_lt
  have big := m.room
  have two : (2 : UInt64).toNat = 2 := rfl
  have w31 : word m 31 = m.read 31 := Mem.word_eq ..
  have bound : ¬ (0x1000000000000000 : UInt64) ≤ w := by
    rw [UInt64.le_iff_toNat_le]; unfold Real at r
    rw [show (0x1000000000000000 : UInt64).toNat = 0x1000000000000000 from rfl]; omega
  have size : (w - 32 < m.read 31) ↔ room w < (m.read 31).toNat := by rw [UInt64.lt_iff_toNat_lt, last_eq m]
  unfold check Spec.SavedVariables.read
  dsimp only
  rw [show shown m 2 = m.read 31 from rfl, w31]
  by_cases c : room w < (m.read 31).toNat
  · rw [ite_eq_left (.inr (size.mpr c)), ite_eq_left c]
    exact ⟨fun _ _ h => (nomatch h), fun _ => read_put_eq, by rw [Mem.rounds_put]; omega⟩
  · rw [ite_eq_right fun h => h.elim bound fun h => c (size.mp h), ite_eq_right c]
    have hc : (m.read 31 + 2).toNat = (m.read 31).toNat + 2 := by
      rw [plus (by rw [two]; unfold room at c; omega), two]
    obtain ⟨k1, five, r1⟩ := sum_did (m := m) (count := m.read 31 + 2) (by rw [hc]; unfold room at c; omega)
    rw [hc] at five r1
    have w5 : word (sum (m.read 31 + 2) m) 5 = (sum (m.read 31 + 2) m).read 5 := Mem.word_eq ..
    have w29 : word (sum (m.read 31 + 2) m) 29 = m.read 29 := (Mem.word_eq ..).trans (k1 29 (by decide))
    have words : ((List.range ((m.read 31).toNat + 2)).map fun i => shown m (1 + i)) =
        tail m ((m.read 31).toNat + 2) :=
      List.map_congr_left fun i _ => by show m.read (29 + (1 + i)) = _; congr 1; omega
    rw [w5, w29, five, words, show shown m 0 = m.read 29 from rfl, show shown m 1 = m.read 30 from rfl]
    generalize sum (m.read 31 + 2) m = m1 at k1 r1
    by_cases s : m.read 29 = Spec.SavedVariables.sum (tail m ((m.read 31).toNat + 2))
    · rw [ite_eq_right fun h => h s.symm, ite_eq_left s]
      obtain ⟨k2, r2, seven⟩ := follow_did (m := m1) (used := m.read 31) r (by omega)
      have w7 : word (follow (m.read 31) m1) 7 = (follow (m.read 31) m1).read 7 := Mem.word_eq ..
      rw [w7]
      have body : (tail m ((m.read 31).toNat + 2)).drop 2 =
          (List.range (m.read 31).toNat).map fun i => m.read (32 + i) := by
        refine List.ext_getElem (by simp [tail]) fun i h1 h2 => ?_
        simp only [tail, List.getElem_drop, List.getElem_map, List.getElem_range]
        congr 1; omega
      have holds_iff : ∀ l, Holds m1 0 (encodeAll l) ∧ total l = (m.read 31).toNat ↔
          (tail m ((m.read 31).toNat + 2)).drop 2 = encodeAll l := by
        intro l
        rw [body]
        constructor
        · rintro ⟨h, t⟩
          refine List.ext_getElem (by simp [t]) fun i h1 h2 => ?_
          rw [← h i h2, k1 _ (by omega)]
          simp
        · intro h
          have len := congrArg List.length h
          simp only [List.length_map, List.length_range, encodeAll_length] at len
          refine ⟨fun j hj => ?_, len.symm⟩
          have e : (encodeAll l)[j] = m.read (32 + j) := by simp only [← h]; simp
          rw [e, k1 _ (by omega)]
      generalize follow (m.read 31) m1 = m2 at k2 r2 seven
      by_cases q : m2.read 7 = m.read 31
      · obtain ⟨l, hl⟩ := seven.mp q
        have dec : decode (m.read 31).toNat ((tail m ((m.read 31).toNat + 2)).drop 2) = some l := by
          rw [(holds_iff l).mp hl]
          have := total_length l
          exact decode_encode (by omega) (by unfold Real at r; unfold room at c; omega)
        rw [ite_eq_right fun h => h q, dec]
        have far : ∀ j, j ≠ 0 → j ≠ 2 → j ≠ 3 → j ≠ 5 → j ≠ 7 →
            (put (put (put m2 2 (m.read 31)) 3 0) 0 1).read j = m.read j := fun j h0 h2 h3 h5 h7 =>
          (read_put_ne h0).trans ((read_put_ne h3).trans ((read_put_ne h2).trans ((k2 j h7).trans (k1 j h5))))
        refine ⟨fun number l' h => ?_, fun h => (nomatch h), by simp only [Mem.rounds_put]; omega⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨read_put_eq, far 30 (by decide) (by decide) (by decide) (by decide) (by decide), ⟨?_, ?_, ?_⟩, ?_⟩
        · rw [show (put (put (put m2 2 (m.read 31)) 3 0) 0 1).read 2 = m.read 31 from
            (read_put_ne (by decide)).trans ((read_put_ne (by decide)).trans read_put_eq)]
          exact hl.2.symm
        · refine hl.1.same fun j _ _ => ?_
          rw [far _ (by omega) (by omega) (by omega) (by omega) (by omega), k1 _ (by omega)]
        · show total l ≤ _; omega
        · exact (read_put_ne (by decide)).trans read_put_eq
      · have dec : decode (m.read 31).toNat ((tail m ((m.read 31).toNat + 2)).drop 2) = none := by
          cases d : decode (m.read 31).toNat ((tail m ((m.read 31).toNat + 2)).drop 2) with
          | none => rfl
          | some l => exact absurd (seven.mpr ⟨l, (holds_iff l).mpr (decode_some d)⟩) q
        rw [ite_eq_left q, dec]
        exact ⟨fun _ _ h => (nomatch h), fun _ => read_put_eq, by rw [Mem.rounds_put]; omega⟩
    · rw [ite_eq_left fun h => s h.symm, ite_eq_right s]
      exact ⟨fun _ _ h => (nomatch h), fun _ => read_put_eq, by rw [Mem.rounds_put]; omega⟩

/-! ## Which variables last -/

theorem letter_iff {l : List UInt8} (small : l.length < 2 ^ 62) {j k : Nat} (hk : k < 4) {i at_ : UInt64}
    (hi : i.toNat = 8 * j + 2 * k) (ha : at_.toNat = k * 16) :
    letter (packed l j) (.ofNat l.length) i at_ = true ↔
      (8 * j + 2 * k < l.length → ¬ (byteAt l (8 * j + 2 * k) = 0 ∧ byteAt l (8 * j + 2 * k + 1) = 0)) := by
  have b0 := byteOf_packed l (8 * j + 2 * k)
  have b1 := byteOf_packed l (8 * j + 2 * k + 1)
  rw [show (8 * j + 2 * k) / 8 = j by omega, show (8 * j + 2 * k) % 8 = 2 * k by omega] at b0
  rw [show (8 * j + 2 * k + 1) / 8 = j by omega, show (8 * j + 2 * k + 1) % 8 = 2 * k + 1 by omega] at b1
  have v : (packed l j >>> at_ % 65536).toNat = byteAt l (8 * j + 2 * k) + 256 * byteAt l (8 * j + 2 * k + 1) := by
    rw [← b0, ← b1, UInt64.toNat_mod, UInt64.toNat_shiftRight, ha, Nat.mod_eq_of_lt (a := k * 16) (by omega),
      Nat.shiftRight_eq_div_pow, show (65536 : UInt64).toNat = 65536 from rfl]
    unfold byteOf
    generalize (packed l j).toNat = x
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]; omega
  unfold letter
  rw [decide_eq_true_iff, UInt64.le_iff_toNat_le, ofNat_nat (by omega), hi, ne_eq, ← UInt64.toNat_inj, v]
  rw [show (0 : UInt64).toNat = 0 from rfl]
  omega

theorem letters_iff {l : List UInt8} (small : l.length < 2 ^ 62) {j : UInt64} (hj : 8 * j.toNat < l.length) :
    letters (packed l j.toNat) (.ofNat l.length) j = true ↔ ∀ k < 4, 8 * j.toNat + 2 * k < l.length →
      ¬ (byteAt l (8 * j.toNat + 2 * k) = 0 ∧ byteAt l (8 * j.toNat + 2 * k + 1) = 0) := by
  have e : (8 * j).toNat = 8 * j.toNat := by
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have a : ∀ c : UInt64, c.toNat < 8 → (8 * j + c).toNat = 8 * j.toNat + c.toNat := fun c hc => by
    rw [plus (by rw [e]; omega), e]
  unfold letters
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    letter_iff small (k := 0) (by decide) (by rw [e]; rfl) (by rfl),
    letter_iff small (k := 1) (by decide) (by rw [a 2 (by decide)]; rfl) (by rfl),
    letter_iff small (k := 2) (by decide) (by rw [a 4 (by decide)]; rfl) (by rfl),
    letter_iff small (k := 3) (by decide) (by rw [a 6 (by decide)]; rfl) (by rfl)]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ k hk
    match k, hk with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
  · intro h
    exact ⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩, h 3 (by decide)⟩

theorem getD_zero (l : List UInt8) (i : Nat) : l.getD i 0 = 0 ↔ byteAt l i = 0 := by
  unfold byteAt; rw [← UInt8.toNat_inj]; rfl

theorem lasts_did (r : Real w) (v : Var m p e) (all : Bool) :
    Compared m (lasts (if all then 1 else 0) p m) (Spec.SavedVariables.lasts all e) (wordsFor e.name.length) := by
  have lt := room_lt w
  have i := v.inside
  have ln := v.name_lt r
  have ld := v.data_lt r
  unfold Entry.size at i
  have c2 : (2 : UInt64).toNat = 2 := rfl
  unfold lasts
  dsimp only
  rw [v.nameLength, v.dataLength, v.attributes]
  have zero : ∀ x : Nat, x < 2 ^ 59 → (UInt64.ofNat x ≠ 0 ↔ x ≠ 0) := fun x h => by
    rw [ne_eq, ← UInt64.toNat_inj, ofNat_nat (by omega)]; exact Iff.rfl
  have even : UInt64.ofNat e.name.length % 2 = 0 ↔ e.name.length % 2 = 0 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod, ofNat_nat (by omega), c2]; exact Iff.rfl
  have one : ((if all then 1 else 0 : UInt64) = 1) ↔ all = true := by cases all <;> decide
  have same : ((e.attributes = 7 ∨ (if all then 1 else 0 : UInt64) = 1 ∧ e.attributes = 3) ∧
      UInt64.ofNat e.name.length ≠ 0 ∧ UInt64.ofNat e.name.length % 2 = 0 ∧ UInt64.ofNat e.data.length ≠ 0) ↔
      (e.attributes = 7 ∨ all = true ∧ e.attributes = 3) ∧ ¬ e.name = [] ∧ e.name.length % 2 = 0 ∧ ¬ e.data = [] := by
    rw [zero _ ln, zero _ ld, even, one, ne_eq, ne_eq, List.length_eq_zero_iff, List.length_eq_zero_iff]
  by_cases c : (e.attributes = 7 ∨ all = true ∧ e.attributes = 3) ∧ ¬ e.name = [] ∧ e.name.length % 2 = 0 ∧ ¬ e.data = []
  · rw [ite_eq_left (same.mpr c)]
    have wn : (wordsOf (.ofNat e.name.length)).toNat = wordsFor e.name.length := by
      rw [wordsOf_eq (by rw [ofNat_nat (by omega)]; omega), ofNat_nat (by omega)]
    have says : Spec.SavedVariables.lasts all e = decide (∀ i < e.name.length / 2,
        ¬ (byteAt e.name (2 * i) = 0 ∧ byteAt e.name (2 * i + 1) = 0)) := by
      unfold Spec.SavedVariables.lasts
      rw [decide_eq_decide]
      simp only [getD_zero, ne_eq]
      exact ⟨fun h => h.2.2.2.2, fun h => ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, h⟩⟩
    rw [says]
    have half := c.2.2.1
    refine loop_rule (P := fun left x m' => x.toNat + left = wordsFor e.name.length ∧
        (∀ j, j ≠ 5 → m'.read j = m.read j) ∧ m'.read 5 = 1 ∧
        m'.rounds + left = m.rounds + wordsFor e.name.length ∧
        ∀ i < e.name.length / 2, i < 4 * x.toNat → ¬ (byteAt e.name (2 * i) = 0 ∧ byteAt e.name (2 * i + 1) = 0))
      (Q := fun m' => Compared m m' _ _) ?_ ?_ ?_
    · rintro left x m' ⟨hx, k, o, rs, before⟩
      have x1 : (x + 1).toNat = x.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
      have p5 : (p + 5).toNat = p.toNat + 5 := plus (by rw [five_eq]; omega)
      have e2 : load m'.tick (p + 5 + x) = packed e.name x.toNat := by
        rw [load_at (by rw [p5]; omega), p5, Mem.read_tick, k _ (by omega), v.fields.name _ (by omega)]
      have li := letters_iff (l := e.name) (by omega) (j := x) (by unfold wordsFor at hx; omega)
      rw [e2]
      by_cases q : letters (packed e.name x.toNat) (.ofNat e.name.length) x = true
      · rw [ite_eq_left q]
        refine ⟨by omega, k, o, by rw [Mem.rounds_tick]; omega, fun i h1 h2 => ?_⟩
        by_cases h : i < 4 * x.toNat
        · exact before i h1 h
        · have := li.mp q (i - 4 * x.toNat) (by omega) (by omega)
          rwa [show 8 * x.toNat + 2 * (i - 4 * x.toNat) = 2 * i by omega] at this
      · rw [ite_eq_right q]
        refine ⟨fun j hj => (read_put_ne hj).trans (k j hj), read_put_eq.trans (ite_eq_right ?_).symm,
          by rw [Mem.rounds_put, Mem.rounds_tick]; omega⟩
        rw [decide_eq_true_iff]
        refine fun h => q (li.mpr fun k hk hl => ?_)
        have := h (4 * x.toNat + k) (by omega)
        rwa [show 2 * (4 * x.toNat + k) = 8 * x.toNat + 2 * k by omega] at this
    · rintro x m' ⟨hx, k, o, rs, before⟩
      refine ⟨k, o.trans (ite_eq_left ?_).symm, by omega⟩
      rw [decide_eq_true_iff]
      exact fun i hi => before i hi (by unfold wordsFor at hx; omega)
    · rw [wn]
      exact ⟨Nat.zero_add _, fun j hj => read_put_ne hj, read_put_eq, by rw [Mem.rounds_put],
        fun i _ h => absurd h (Nat.not_lt_zero _)⟩
  · rw [ite_eq_right fun h => c (same.mp h)]
    have no : Spec.SavedVariables.lasts all e = false := by
      unfold Spec.SavedVariables.lasts
      rw [decide_eq_false_iff_not]
      exact fun h => c ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    rw [no]
    exact ⟨fun j hj => read_put_ne hj, read_put_eq, by rw [Mem.rounds_put]; omega⟩

/-- What a search for a variable that lasts leaves: that of `Searched`, and the place after the variable. -/
theorem next_did {front l : List Entry} (r : Real w) (h : In m (front ++ l)) (hp : p.toNat = total front)
    (all : Bool) :
    (∀ j, j ≠ 1 → j ≠ 4 → j ≠ 5 → j ≠ 6 → (next w (if all then 1 else 0) p m).read j = m.read j) ∧
      (next w (if all then 1 else 0) p m).rounds ≤ m.rounds + total l + 1 ∧
      (((next w (if all then 1 else 0) p m).read 4 = 0 ∧ ∀ e ∈ l, Spec.SavedVariables.lasts all e = false) ∨
        ∃ pre e post, l = pre ++ e :: post ∧ (next w (if all then 1 else 0) p m).read 4 = 1 ∧
          ((next w (if all then 1 else 0) p m).read 1).toNat = total front + total pre ∧
          ((next w (if all then 1 else 0) p m).read 6).toNat = total front + total pre + e.size ∧
          Spec.SavedVariables.lasts all e = true ∧ ∀ x ∈ pre, Spec.SavedVariables.lasts all x = false) := by
  have s : Searched m _ front l (Spec.SavedVariables.lasts all) :=
    walk (look := lasts (if all then 1 else 0)) (yes := fun _ m => word m 5 = 1) (p := p) r h hp
      fun m' p e k v => by
        have c := lasts_did r v all
        refine ⟨c.keeps, Nat.le_trans c.rounds (by unfold Entry.size; omega), ?_⟩
        rw [Mem.word_eq, five_eq, c.says]
        split
        next h => simp [h]
        next h => simp [h]
  unfold next
  dsimp only
  generalize loop _ p _ _ = m1 at s ⊢
  have w1 : word m1 1 = m1.read 1 := Mem.word_eq ..
  rw [w1]
  refine ⟨fun j h1 h4 h5 h6 => (read_put_ne h6).trans (s.keeps j h1 h4 h5), s.rounds, ?_⟩
  rw [read_put_ne (i := 6) (j := 4) (by decide), read_put_ne (i := 6) (j := 1) (by decide),
    show (put m1 6 (m1.read 1 + sizeAt m1 (m1.read 1))).read 6 = _ from read_put_eq]
  rcases s.found with z | ⟨pre, e, post, rfl, one, at_, g, no⟩
  · exact .inl z
  · refine .inr ⟨pre, e, post, rfl, one, at_, ?_, g, no⟩
    have i1 : In m1 ((front ++ pre) ++ e :: post) := by rw [List.append_assoc]; exact s.in h
    have v := i1.var (p := m1.read 1) (by rw [at_, total_append])
    have sz := v.size r
    have := v.inside; have := room_lt w
    rw [plus (by rw [sz]; omega), sz, at_]

/-! ## The other two -/

theorem newer_did (m : Mem w) : (newer w m).read 0 =
    (if Spec.SavedVariables.newer (m.read 0) (m.read 1) then 1 else 0) ∧ (newer w m).rounds = m.rounds := by
  unfold newer Spec.SavedVariables.newer
  have a : word m 0 = m.read 0 := Mem.word_eq ..
  have b : word m 1 = m.read 1 := Mem.word_eq ..
  have i : m.read 0 - m.read 1 < 0x8000000000000000 ↔ (m.read 0 - m.read 1).toNat < 2 ^ 63 := UInt64.lt_iff_toNat_lt
  rw [a, b]
  by_cases c : (m.read 0 - m.read 1).toNat < 2 ^ 63
  · rw [ite_eq_left (i.mpr c), decide_eq_true c]; exact ⟨read_put_eq, rfl⟩
  · rw [ite_eq_right fun h => c (i.mp h), decide_eq_false c]; exact ⟨read_put_eq, rfl⟩

/-- An answer as the number that stands for it. -/
def kindNumber : LeanBoot.SavedVariables.Kind → UInt64
  | .foreign => 0
  | .ours => 1
  | .blank => 2

theorem little_byte : ∀ (b : Bytes) (count at_ i : Nat), i < count → b.little at_ count ≠ 0 ∨ b.byte (at_ + i) = 0 := by
  intro b count
  induction count with
  | zero => intro _ _ h; cases h
  | succ count ih =>
    intro at_ i hi
    simp only [Bytes.little]
    cases i with
    | zero =>
      by_cases c : b.byte at_ = 0
      · exact .inr c
      · refine .inl ?_
        have : (b.byte at_).toNat ≠ 0 := fun h => c (UInt8.toNat_inj.mp h)
        omega
    | succ i =>
      rcases ih (at_ + 1) i (by omega) with h | h
      · exact .inl (by omega)
      · exact .inr (by rw [← h]; congr 1; omega)

theorem marked_iff (t : Input n) : marked t = true ↔ 24 ≤ t.view.size ∧ t.view.little 0 8 = 0x6f6f622d6e61656c ∧
    t.view.little 8 8 = 0x7365756c61762074 ∧ t.view.little 16 8 = 1 := by
  have a := HashList.long_eq t 0 (by decide); have b := HashList.long_eq t 8 (by decide)
  have c := HashList.long_eq t 16 (by decide)
  have x : (0x6f6f622d6e61656c : UInt64).toNat = 0x6f6f622d6e61656c := by decide
  have y : (0x7365756c61762074 : UInt64).toNat = 0x7365756c61762074 := by decide
  unfold marked
  rw [decide_eq_true_iff, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, ← UInt64.toNat_inj, ← UInt64.toNat_inj,
    a, b, c, x, y]
  exact Iff.rfl

theorem zeros_iff (b : Bytes) (k : Nat) : b.slice 0 k = List.replicate k 0 ↔ ∀ i < k, b.byte i = 0 := by
  unfold Bytes.slice
  rw [List.eq_replicate_iff]
  simp

theorem kind_did (t : Input n) (m : Mem w) :
    (kind t m).read 0 = kindNumber (Spec.SavedVariables.kind t.view) ∧
      (kind t m).rounds ≤ m.rounds + n.toNat := by
  unfold kind Spec.SavedVariables.kind
  by_cases c : marked t = true
  · rw [ite_eq_left c, ite_eq_left ((marked_iff t).mp c)]
    exact ⟨read_put_eq, by rw [Mem.rounds_put]; omega⟩
  · rw [ite_eq_right c, ite_eq_right fun h => c ((marked_iff t).mpr h)]
    have size : t.view.size = n.toNat := rfl
    rw [size]
    refine loop_rule (P := fun left i m' => i.toNat + left = n.toNat ∧ m'.read 0 = 2 ∧
        m'.rounds + left = m.rounds + n.toNat ∧ ∀ k < i.toNat, t.view.byte k = 0)
      (Q := fun m' => m'.read 0 = kindNumber (if t.view.slice 0 n.toNat = List.replicate n.toNat 0 then .blank
        else .foreign) ∧ m'.rounds ≤ m.rounds + n.toNat) ?_ ?_ ?_
    · rintro left i m' ⟨h1, h2, h3, h4⟩
      have lt := n.toNat_lt
      have e : (i + 1).toNat = i.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
      have b : t.at i = 0 ↔ t.view.byte i.toNat = 0 := by
        rw [← UInt64.toNat_inj, at_eq, ← UInt8.toNat_inj]; exact Iff.rfl
      by_cases z : t.at i = 0
      · rw [ite_eq_left z]
        refine ⟨by omega, h2, by rw [Mem.rounds_tick]; omega, fun k hk => ?_⟩
        by_cases q : k = i.toNat
        · rw [q]; exact b.mp z
        · exact h4 k (by omega)
      · rw [ite_eq_right z, ite_eq_right fun h => z (b.mpr ((zeros_iff _ _).mp h _ (by omega)))]
        exact ⟨read_put_eq, by rw [Mem.rounds_put, Mem.rounds_tick]; omega⟩
    · rintro i m' ⟨h1, h2, h3, h4⟩
      rw [ite_eq_left ((zeros_iff _ _).mpr fun k hk => h4 k (by omega))]
      exact ⟨h2, by omega⟩
    · exact ⟨Nat.zero_add _, read_put_eq, by rw [Mem.rounds_put], fun k hk => absurd hk (Nat.not_lt_zero _)⟩

/-! ## Beside the specification -/

theorem mem_all (c : Variables.Sizes) (x : Nat → UInt64) (j : Nat) :
    (c.mem x).read j = if j < c.words.toNat then x j else 0 := by
  by_cases h : j < c.words.toNat <;> simp [Variables.Sizes.mem, Mem.read, Array.getD_eq_getD_getElem?, h]

/-- What the caller makes of a copy that was looked at. -/
noncomputable def opened (m : Mem w) : Option (UInt64 × List Entry) :=
  if m.read 0 = 1 then some (m.read 30, (state m).entries) else none

theorem Checked.opened (r : Real w) {answer : Option (UInt64 × List Entry)} (c : Checked m m' answer) :
    opened m' = answer := by
  unfold SavedVariables.opened
  cases answer with
  | none => rw [c.bad rfl]; exact ite_eq_right (by decide)
  | some x =>
    obtain ⟨a, b, h⟩ := c.good x.1 x.2 rfl
    rw [a, ite_eq_left rfl, b, h.state_eq r]

/-- The linked call `lean_boot_saved_kind` beside its specification. Its input is the bytes, and what the words held. -/
noncomputable def kinder : LeanBoot.Core LeanBoot.Core.Sizes ((Nat → UInt8) × (Nat → UInt64)) UInt64 where
  specification s i := kindNumber (Spec.SavedVariables.kind (DeviceTree.bytes s.bytes.toNat i.1))
  running s i := (kindCall s.bytes s.words (DeviceTree.input s.bytes i.1) (s.mem i.2)).read 0
  rounds s i := (kindCall s.bytes s.words (DeviceTree.input s.bytes i.1) (s.mem i.2)).rounds
  budget s := s.bytes.toNat

theorem kinder_kept : kinder.Promise where
  equal s i := by
    have := (kind_did (DeviceTree.input s.bytes i.1) (s.mem i.2)).1
    rw [DeviceTree.input_view] at this
    exact this
  bounded s i := by
    have := (kind_did (DeviceTree.input s.bytes i.1) (s.mem i.2)).2
    rw [s.mem_rounds, Nat.zero_add] at this
    exact this

/-- The linked call `lean_boot_saved_check`. Its input is the words, which hold anything. -/
noncomputable def checker : LeanBoot.Core Variables.Sizes (Nat → UInt64) (Option (UInt64 × List Entry)) where
  specification c x := Spec.SavedVariables.read (room c.words) fun i => if 29 + i < c.words.toNat then x (29 + i) else 0
  running c x := opened (check c.words (c.mem x))
  rounds c x := (check c.words (c.mem x)).rounds
  budget c := 2 * room c.words + 2

theorem checker_kept : checker.Promise where
  equal c x := by
    have s : shown (c.mem x) = fun i => if 29 + i < c.words.toNat then x (29 + i) else 0 :=
      funext fun i => mem_all c x (29 + i)
    have := (check_did c.real (c.mem x)).opened c.real
    rw [s] at this
    exact this
  bounded c x := by
    have := (check_did c.real (c.mem x)).rounds
    rw [Variables.Sizes.mem, Mem.rounds_holding, Nat.zero_add] at this
    exact this

/-- The words of a copy, as the caller writes them to a disk. -/
noncomputable def written (m : Mem w) : List UInt64 := (List.range (3 + (m.read 31).toNat)).map (shown m)

theorem written_eq {l : List Entry} (h : In m l) (number : UInt64) :
    written (stamp w number m) = image number l := by
  obtain ⟨s, -, u, -⟩ := stamp_did h number
  unfold written
  rw [u, h.used]
  refine List.ext_getElem (by simp [image, covered]; omega) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range]
  exact s i h2

/-- The linked call `lean_boot_saved_stamp`, on a store after any calls. -/
noncomputable def stamper : LeanBoot.Core Variables.Sizes (Life × UInt64) (List UInt64) where
  specification c x := image x.2 (x.1.leads (room c.words)).entries
  running c x := written (stamp c.words x.2 (x.1.now c))
  rounds c x := (stamp c.words x.2 (x.1.now c)).rounds - (x.1.now c).rounds
  budget c := room c.words + 2

theorem stamper_kept : stamper.Promise where
  equal c x := written_eq (x.1.right c).1.entries x.2
  bounded c x := by
    have h := (x.1.right c).1.entries
    have := (stamp_did h x.2).2.2.2.2
    have := h.fits
    simp only [stamper]; omega

/-- The linked call `lean_boot_saved_next`, on a store after any calls, from behind the first few of its variables. -/
noncomputable def nexter : LeanBoot.Core Variables.Sizes (Life × Bool × Nat) (Option Entry) where
  specification c x :=
    ((x.1.leads (room c.words)).entries.drop x.2.2).find? (Spec.SavedVariables.lasts x.2.1)
  running c x :=
    let p := .ofNat (total ((x.1.leads (room c.words)).entries.take x.2.2))
    let m := next c.words (if x.2.1 then 1 else 0) p (x.1.now c)
    if m.read 4 = 1 then entry m (m.read 1) else none
  rounds c x :=
    let p := .ofNat (total ((x.1.leads (room c.words)).entries.take x.2.2))
    (next c.words (if x.2.1 then 1 else 0) p (x.1.now c)).rounds - (x.1.now c).rounds
  budget c := room c.words + 1

/-- What the caller finds after a search. -/
theorem next_finds {front l : List Entry} (r : Real w) (h : In m (front ++ l)) (hp : p.toNat = total front)
    (all : Bool) : (if (next w (if all then 1 else 0) p m).read 4 = 1 then
      entry (next w (if all then 1 else 0) p m) ((next w (if all then 1 else 0) p m).read 1) else none) =
      l.find? (Spec.SavedVariables.lasts all) := by
  obtain ⟨k, -, f⟩ := next_did r h hp all
  have h' : In (next w (if all then 1 else 0) p m) (front ++ l) :=
    h.same (k 2 (by decide) (by decide) (by decide) (by decide)) fun j _ =>
      k j (by omega) (by omega) (by omega) (by omega)
  rcases f with ⟨z, no⟩ | ⟨pre, e, post, rfl, one, at_, -, g, no⟩
  · rw [z, ite_eq_right (by decide), List.find?_eq_none.mpr fun x hx => by rw [no x hx]; simp]
  · rw [one, ite_eq_left rfl, find_eq g no]
    have i1 : In (next w (if all then 1 else 0) p m) ((front ++ pre) ++ e :: post) := by
      rw [List.append_assoc]; exact h'
    exact (i1.var (by rw [at_, total_append])).entry_eq r

theorem nexter_kept : nexter.Promise where
  equal c x := by
    have h := (x.1.right c).1.entries
    rw [← List.take_append_drop x.2.2 (x.1.leads (room c.words)).entries] at h
    have f := h.fits
    rw [total_append] at f
    have := room_lt c.words
    exact next_finds c.real h (ofNat_nat (by omega)) x.2.1
  bounded c x := by
    have h := (x.1.right c).1.entries
    rw [← List.take_append_drop x.2.2 (x.1.leads (room c.words)).entries] at h
    have f := h.fits
    rw [total_append] at f
    have := room_lt c.words
    have := (next_did c.real h (p := .ofNat _) (ofNat_nat (by omega)) x.2.1).2.1
    simp only [nexter]; omega

/-- The linked call `lean_boot_saved_newer`. Its input is the words, with the two numbers in the first. -/
noncomputable def comparer : LeanBoot.Core Variables.Sizes (Nat → UInt64) UInt64 where
  specification _ x := if Spec.SavedVariables.newer (x 0) (x 1) then 1 else 0
  running c x := (newer c.words (c.mem x)).read 0
  rounds c x := (newer c.words (c.mem x)).rounds
  budget _ := 0

theorem comparer_kept : comparer.Promise where
  equal c x := by
    have e := c.enough
    have := (newer_did (c.mem x)).1
    rw [mem_all c x 0, mem_all c x 1, ite_eq_left (show 0 < c.words.toNat by omega),
      ite_eq_left (show 1 < c.words.toNat by omega)] at this
    exact this
  bounded c x := Nat.le_of_eq ((newer_did (c.mem x)).2.trans (Mem.rounds_holding ..))

end LeanBoot.Core.SavedVariables

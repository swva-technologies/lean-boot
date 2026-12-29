-- SPDX-License-Identifier: MIT
import LeanBoot.DeviceTree.Refinement.Linked
import LeanBoot.Sha256.Impl
import LeanBoot.Sha256.Spec
import LeanSha256.Hash.Refinement

/-!
# SHA-256: the core keeps its promises

What the rounds on a block compute is proved in the library `LeanSha256` (decision D79). Messages in pieces are
proved here.

`starter`, `adder` and `ender` are the linked calls beside their specifications.
-/

namespace LeanBoot.Spec.Sha256

open LeanSha256.Spec

/-! ## What the definitions give -/

/-- A schedule asks for no more than the block's 16 words. -/
theorem schedule_congr {f g : Nat → UInt32} (h : ∀ t < 16, f t = g t) (n : Nat) :
    schedule f n = schedule g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold schedule
    rw [ih]
    by_cases c : n < 16
    · simp only [c, ite_true, h n c]
    · simp only [c, ite_false]

theorem compress_congr (s : State) {f g : Nat → UInt32} (h : ∀ t < 16, f t = g t) :
    compress s f = compress s g := by
  unfold compress
  rw [schedule_congr h]

theorem wordAt_congr {l l' : List UInt8} {q : Nat}
    (h : ∀ i < 4, l.getD (q + i) 0 = l'.getD (q + i) 0) : wordAt l q = wordAt l' q := by
  unfold wordAt
  simp only [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem absorbed_succ (l : List UInt8) (b : Nat) :
    absorbed l (b + 1) = compress (absorbed l b) fun t => wordAt l (64 * b + 4 * t) := by
  simp [absorbed, List.range_succ]

/-- The hash value after some blocks rests on the bytes of those blocks alone. -/
theorem absorbed_congr {l l' : List UInt8} {b : Nat}
    (h : ∀ i < 64 * b, l.getD i 0 = l'.getD i 0) : absorbed l b = absorbed l' b := by
  induction b with
  | zero => simp [absorbed]
  | succ b ih =>
    rw [absorbed_succ, absorbed_succ, ih fun i hi => h i (by omega)]
    exact compress_congr _ fun t ht => wordAt_congr fun i hi => h _ (by omega)

end LeanBoot.Spec.Sha256

namespace LeanBoot.Core.Sha256

open LeanBoot.Spec.Sha256 (absorbed_congr absorbed_succ wordAt_congr progress both)
open LeanSha256.Spec (State wordAt absorbed pad pad_length pad_getD lengthByte digest)
open LeanSha256.Core (pair output)
open LeanSha256.Refinement (first_pair second_pair pair_wordAt split_bytes)
open LeanBoot.Core.DeviceTree (bytes input input_view)
open Mem (word put)

variable {n w : UInt64}

/-! ## Pairs of words -/

/-- The pairs of a hash value, in the order in which the core keeps them. -/
def pairs (s : State) : Nat → UInt64
  | 0 => pair s.a s.e
  | 1 => pair s.b s.f
  | 2 => pair s.c s.g
  | _ => pair s.d s.h

theorem output_eq (s : State) :
    output (pairs s 0) (pairs s 1) 0 = s.word 0 ∧ output (pairs s 2) (pairs s 3) 0 = s.word 1 ∧
      output (pairs s 0) (pairs s 1) 1 = s.word 2 ∧ output (pairs s 2) (pairs s 3) 1 = s.word 3 := by
  have h := LeanSha256.Refinement.output_eq_spec s
  simp only [List.range, List.range.loop, List.map, List.cons.injEq, and_true] at h
  exact h

/-! ## Memory -/

theorem load_eq (m : Mem w) (i : UInt64) (h : i.toNat < 32) : load m i = m.read i.toNat := by
  unfold load
  rw [Mem.word_eq, UInt64.toNat_and, show (31 : UInt64).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem read_store (m : Mem w) (i v : UInt64) (h : i.toNat < 32) (j : Nat) :
    (store m i v).read j = if j = i.toNat then v else m.read j := by
  unfold store
  rw [Mem.read_put, UInt64.toNat_and, show (31 : UInt64).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

/-! ## One block -/

/-- A block, whatever its words are, gives the next hash value and leaves zeros. -/
theorem compress_did {blk : Nat → UInt32} {s : State} {m : Mem w}
    (hash : ∀ i < 4, m.read i = pairs s i)
    (block : ∀ j < 8, m.read (4 + j) = pair (blk (2 * j)) (blk (2 * j + 1))) :
    (∀ i < 4, (compress m).read i = pairs (LeanSha256.Spec.compress s blk) i) ∧
      (∀ j < 8, (compress m).read (4 + j) = 0) ∧
      (∀ j, 12 ≤ j → (compress m).read j = m.read j) ∧
      (compress m).rounds = m.rounds := by
  have a0 := hash 0 (by decide); have a1 := hash 1 (by decide)
  have a2 := hash 2 (by decide); have a3 := hash 3 (by decide)
  have b0 := block 0 (by decide); have b1 := block 1 (by decide)
  have b2 := block 2 (by decide); have b3 := block 3 (by decide)
  have b4 := block 4 (by decide); have b5 := block 5 (by decide)
  have b6 := block 6 (by decide); have b7 := block 7 (by decide)
  simp only [Nat.reduceAdd, Nat.reduceMul, pairs] at a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 b6 b7
  rw [← LeanSha256.Refinement.compress_eq_spec]
  unfold compress LeanSha256.Core.compressPairs
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, a0, a1, a2, a3, b0, b1, b2, b3, b4, b5, b6,
    b7, first_pair, second_pair]
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun j hj => ?_, by simp only [Mem.rounds_put]⟩
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with e | e | e | e <;> subst e <;> simp [Mem.read_put, pairs]
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with e | e | e | e | e | e | e | e <;> subst e <;> simp [Mem.read_put]
  · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    iterate 12 rw [ite_eq_right (by omega)]

/-! ## A message so far -/

/-- The eight bytes at `q`, as the core holds them. -/
def pairAt (l : List UInt8) (q : Nat) : UInt64 := pair (wordAt l q) (wordAt l (q + 4))

theorem pairAt_congr {l l' : List UInt8} {q : Nat}
    (h : ∀ i < 8, l.getD (q + i) 0 = l'.getD (q + i) 0) : pairAt l q = pairAt l' q := by
  have a : wordAt l q = wordAt l' q := wordAt_congr fun i hi => h i (by omega)
  have b : wordAt l (q + 4) = wordAt l' (q + 4) := wordAt_congr fun i hi => by
    rw [Nat.add_assoc]; exact h (4 + i) (by omega)
  unfold pairAt
  rw [a, b]

theorem getD_append (l x : List UInt8) (i : Nat) :
    (l ++ x).getD i 0 = if i < l.length then l.getD i 0 else x.getD (i - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

theorem getD_past {l : List UInt8} {i : Nat} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem pairAt_past {l : List UInt8} {q : Nat} (h : l.length ≤ q) : pairAt l q = 0 := by
  rw [pairAt_congr (l' := []) fun i _ => by rw [getD_past (by omega)]; rfl]
  have z : wordAt [] q = 0 ∧ wordAt [] (q + 4) = 0 := by simp [wordAt]
  unfold pairAt
  rw [z.1, z.2]
  decide

/-- The memory holds the hash value of `b` blocks and the bytes of the next. -/
structure At (l : List UInt8) (b : Nat) (m : Mem w) : Prop where
  /-- The hash value. -/
  hash : ∀ i < 4, m.read i = pairs (absorbed l b) i
  /-- The block. -/
  block : ∀ j < 8, m.read (4 + j) = pairAt l (64 * b + 8 * j)

theorem At.congr {l l' : List UInt8} {b : Nat} {m : Mem w} (h : At l b m)
    (e : ∀ i < 64 * b + 64, l.getD i 0 = l'.getD i 0) : At l' b m where
  hash i hi := by rw [h.hash i hi, absorbed_congr fun i hi => e i (by omega)]
  block j hj := by rw [h.block j hj]; exact pairAt_congr fun i hi => e _ (by omega)

theorem At.next {l : List UInt8} {b : Nat} {m : Mem w} (h : At l b m)
    (e : l.length ≤ 64 * b + 64) : At l (b + 1) (compress m) ∧
      (∀ j, 12 ≤ j → (compress m).read j = m.read j) ∧
      (compress m).rounds = m.rounds := by
  have d := compress_did (blk := fun t => wordAt l (64 * b + 4 * t)) h.hash fun j hj => by
    rw [h.block j hj]
    unfold pairAt
    rw [show 64 * b + 4 * (2 * j) = 64 * b + 8 * j by omega,
      show 64 * b + 4 * (2 * j + 1) = 64 * b + 8 * j + 4 by omega]
  refine ⟨⟨fun i hi => ?_, fun j hj => ?_⟩, d.2.2.1, d.2.2.2⟩
  · rw [d.1 i hi, absorbed_succ]
  · rw [d.2.1 j hj, pairAt_past (by omega)]

/-- What the first 13 words hold when the message so far is `l`. -/
structure Held (l : List UInt8) (m : Mem w) : Prop where
  /-- The hash value and the block. -/
  rest : At l (l.length / 64) m
  /-- The length. -/
  length : m.read 12 = .ofNat l.length

/-- Eight bytes as one number, the first in the highest place. -/
def big (g : Nat → Nat) : Nat :=
  g 0 * 2 ^ 56 + g 1 * 2 ^ 48 + g 2 * 2 ^ 40 + g 3 * 2 ^ 32 + g 4 * 2 ^ 24 + g 5 * 2 ^ 16 +
    g 6 * 2 ^ 8 + g 7

theorem fill {g : Nat → Nat} {z y : Nat} (hz : z < 8) (hy : y < 2 ^ 8) (small : ∀ i, g i < 2 ^ 8)
    (none : ∀ i, z ≤ i → g i = 0) : (big g + y * 2 ^ (56 - 8 * z) % 2 ^ 64) % 2 ^ 64 =
      big fun i => if i < z then g i else if i = z then y else 0 := by
  have b0 := small 0; have b1 := small 1; have b2 := small 2; have b3 := small 3
  have b4 := small 4; have b5 := small 5; have b6 := small 6
  have n0 := none 0; have n1 := none 1; have n2 := none 2; have n3 := none 3
  have n4 := none 4; have n5 := none 5; have n6 := none 6; have n7 := none 7
  clear small none
  unfold big
  have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by omega
  rcases this with e | e | e | e | e | e | e | e <;> subst e <;>
    simp only [Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false, Nat.lt_irrefl, Nat.reduceMul,
      Nat.reduceSub] <;> omega

/-- One more byte in the block. -/
theorem place_did {l : List UInt8} {b : Nat} {m : Mem w} {p x : UInt64} (h : At l b m)
    (hp : 64 * b + p.toNat = l.length) (small : p.toNat < 64) (y : UInt8) (hx : x.toNat = y.toNat) :
    At (l ++ [y]) b (place m p x) ∧ (∀ j, 12 ≤ j → (place m p x).read j = m.read j) ∧
      (place m p x).rounds = m.rounds := by
  have hy := y.toNat_lt
  have q : (p >>> 3).toNat = p.toNat / 8 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have r : (p &&& 7).toNat = p.toNat % 8 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 3
  have at_ : ((4 : UInt64) + p >>> 3).toNat = 4 + p.toNat / 8 := by
    rw [UInt64.toNat_add, q]; simp only [UInt64.toNat_ofNat]; omega
  have s : ((56 : UInt64) - 8 * (p &&& 7)).toNat = 56 - 8 * (p.toNat % 8) := by
    rw [UInt64.toNat_sub, UInt64.toNat_mul, r]; simp only [UInt64.toNat_ofNat]; omega
  unfold place
  simp only
  refine ⟨⟨fun i hi => ?_, fun j hj => ?_⟩, fun j hj => ?_, rfl⟩
  · rw [read_store _ _ _ (by omega), at_, ite_eq_right (by omega), h.hash i hi,
      absorbed_congr (l' := l ++ [y]) fun i hi => by rw [getD_append, ite_eq_left (by omega)]]
  · rw [read_store _ _ _ (by omega), at_, load_eq _ _ (by omega), at_]
    by_cases e : j = p.toNat / 8
    · rw [ite_eq_left (by omega), h.block _ (by omega), ← e]
      rw [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_shiftLeft, s, hx]
      unfold pairAt
      rw [pair_wordAt, pair_wordAt]
      have old : ∀ i, (l ++ [y]).getD (64 * b + 8 * j + i) 0 =
          if i < p.toNat % 8 then l.getD (64 * b + 8 * j + i) 0 else if i = p.toNat % 8 then y else 0 := by
        intro i
        rw [getD_append]
        by_cases c : i < p.toNat % 8
        · rw [ite_eq_left (by omega), ite_eq_left c]
        · rw [ite_eq_right (by omega), ite_eq_right c]
          by_cases c' : i = p.toNat % 8
          · rw [ite_eq_left c', show 64 * b + 8 * j + i - l.length = 0 by omega]; rfl
          · rw [ite_eq_right c', getD_past (by simp only [List.length_singleton]; omega)]
      have f := fill (g := fun i => (l.getD (64 * b + 8 * j + i) 0).toNat) (z := p.toNat % 8)
        (y := y.toNat) (by omega) hy (fun i => (l.getD _ 0).toNat_lt) fun i hi => by
          rw [getD_past (by omega)]; rfl
      simp only [old]
      rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := 56 - _) (by omega)]
      have cast : ∀ i, (if i < p.toNat % 8 then l.getD (64 * b + 8 * j + i) 0
          else if i = p.toNat % 8 then y else 0).toNat = if i < p.toNat % 8
          then (l.getD (64 * b + 8 * j + i) 0).toNat else if i = p.toNat % 8 then y.toNat else 0 := by
        intro i; split
        · rfl
        · split <;> rfl
      simp only [cast]
      exact f
    · rw [ite_eq_right (by omega), h.block j hj]
      exact pairAt_congr fun i hi => by
        rw [getD_append]
        by_cases c : 64 * b + 8 * j + i < l.length
        · rw [ite_eq_left c]
        · rw [ite_eq_right c, getD_past (by omega), getD_past (by simp only [List.length_singleton]; omega)]
  · rw [read_store _ _ _ (by omega), at_, ite_eq_right (by omega)]

/-- Eight more bytes in the block, where a word of it starts. -/
theorem eight_did {l x : List UInt8} {b : Nat} {m : Mem w} {p v : UInt64} (h : At l b m)
    (hp : 64 * b + p.toNat = l.length) (small : p.toNat < 64) (whole : p.toNat % 8 = 0)
    (hx : x.length = 8) (hv : v.toNat = big fun i => (x.getD i 0).toNat) :
    At (l ++ x) b (store m ((4 : UInt64) + p >>> 3) v) ∧
      (∀ j, 12 ≤ j → (store m ((4 : UInt64) + p >>> 3) v).read j = m.read j) := by
  have q : (p >>> 3).toNat = p.toNat / 8 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have at_ : ((4 : UInt64) + p >>> 3).toNat = 4 + p.toNat / 8 := by
    rw [UInt64.toNat_add, q]; simp only [UInt64.toNat_ofNat]; omega
  refine ⟨⟨fun i hi => ?_, fun j hj => ?_⟩, fun j hj => ?_⟩
  · rw [read_store _ _ _ (by omega), at_, ite_eq_right (by omega), h.hash i hi,
      absorbed_congr (l' := l ++ x) fun i hi => by rw [getD_append, ite_eq_left (by omega)]]
  · rw [read_store _ _ _ (by omega), at_]
    by_cases e : j = p.toNat / 8
    · rw [ite_eq_left (by omega), ← UInt64.toNat_inj, hv]
      unfold pairAt
      rw [pair_wordAt]
      have new : ∀ i, (l ++ x).getD (64 * b + 8 * j + i) 0 = x.getD i 0 := fun i => by
        rw [getD_append, ite_eq_right (by omega), show 64 * b + 8 * j + i - l.length = i by omega]
      simp only [new]
      rfl
    · rw [ite_eq_right (by omega), h.block j hj]
      exact pairAt_congr fun i hi => by
        rw [getD_append]
        by_cases c : 64 * b + 8 * j + i < l.length
        · rw [ite_eq_left c]
        · rw [ite_eq_right c, getD_past (by omega), getD_past (by omega)]
  · rw [read_store _ _ _ (by omega), at_, ite_eq_right (by omega)]

theorem slice_getD (v : Bytes) (i k j : Nat) :
    (v.slice i k).getD j 0 = if j < k then v.byte (i + j) else 0 := by
  unfold Bytes.slice
  by_cases h : j < k <;> simp [List.getD_eq_getElem?_getD, h]

theorem slice_add (v : Bytes) (i k : Nat) :
    v.slice 0 (i + k) = v.slice 0 i ++ v.slice i k := by
  simp [Bytes.slice, List.range_add]

theorem slice_length (v : Bytes) (i k : Nat) : (v.slice i k).length = k := by simp [Bytes.slice]

theorem eight_eq (t : Input n) {i : UInt64} (h : i.toNat + 8 ≤ n.toNat) :
    (eight t i).toNat = big fun j => ((t.view.slice i.toNat 8).getD j 0).toNat := by
  have hn := n.toNat_lt
  have a : ∀ c : UInt64, c.toNat < 8 →
      (t.at (i + c)).toNat = ((t.view.slice i.toNat 8).getD c.toNat 0).toNat := by
    intro c hc
    rw [at_eq, slice_getD, ite_eq_left hc, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have a0 := a 0 (by decide); have a1 := a 1 (by decide); have a2 := a 2 (by decide)
  have a3 := a 3 (by decide); have a4 := a 4 (by decide); have a5 := a 5 (by decide)
  have a6 := a 6 (by decide); have a7 := a 7 (by decide)
  rw [UInt64.add_zero] at a0
  have small : ∀ j, ((t.view.slice i.toNat 8).getD j 0).toNat < 2 ^ 8 := fun j => UInt8.toNat_lt _
  unfold eight big
  simp only [UInt64.toNat_add, UInt64.toNat_shiftLeft, a0, a1, a2, a3, a4, a5, a6, a7,
    Nat.shiftLeft_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have b0 := small 0; have b1 := small 1; have b2 := small 2; have b3 := small 3
  have b4 := small 4; have b5 := small 5; have b6 := small 6; have b7 := small 7
  clear small a a0 a1 a2 a3 a4 a5 a6 a7
  generalize ((t.view.slice i.toNat 8).getD 0 0).toNat = c0 at *
  generalize ((t.view.slice i.toNat 8).getD 1 0).toNat = c1 at *
  generalize ((t.view.slice i.toNat 8).getD 2 0).toNat = c2 at *
  generalize ((t.view.slice i.toNat 8).getD 3 0).toNat = c3 at *
  generalize ((t.view.slice i.toNat 8).getD 4 0).toNat = c4 at *
  generalize ((t.view.slice i.toNat 8).getD 5 0).toNat = c5 at *
  generalize ((t.view.slice i.toNat 8).getD 6 0).toNat = c6 at *
  generalize ((t.view.slice i.toNat 8).getD 7 0).toNat = c7 at *
  omega

/-- A message that has grown inside of its block is held again once a full block is worked on. -/
theorem grown {l : List UInt8} {b : Nat} {m : Mem w} {c : Prop} [Decidable c] (h : At l b m)
    (len : m.read 12 = .ofNat l.length) (lo : 64 * b ≤ l.length) (hi : l.length ≤ 64 * b + 64)
    (full : c ↔ l.length = 64 * b + 64) :
    let m' := if c then compress m else m
    Held l m' ∧ (∀ j, 17 ≤ j → m'.read j = m.read j) ∧
      m'.rounds = m.rounds := by
  by_cases hc : c
  · have d := h.next hi
    have e := full.mp hc
    simp only [hc, ite_true]
    refine ⟨⟨?_, by rw [d.2.1 12 (by omega), len]⟩, fun j hj => d.2.1 j (by omega), d.2.2⟩
    rw [show l.length / 64 = b + 1 by omega]
    exact d.1
  · have e := mt full.mpr hc
    simp only [hc, ite_false]
    refine ⟨⟨?_, len⟩, fun j _ => trivial, trivial⟩
    rw [show l.length / 64 = b by omega]
    exact h

theorem ofNat_add (x y : Nat) : UInt64.ofNat x + UInt64.ofNat y = UInt64.ofNat (x + y) := by
  rw [← UInt64.toNat_inj, UInt64.toNat_add]
  simp only [UInt64.toNat_ofNat']
  omega

/-- What the loop over the input holds after `i` bytes, with so many rounds left. Each byte has a round
at most, and a block has none of its own. -/
structure Going (a : List UInt8) (v : Bytes) (n : Nat) (m₀ : Mem w) (left i : Nat) (m : Mem w) :
    Prop where
  /-- The message is that much longer. -/
  held : Held (a ++ v.slice 0 i) m
  /-- Nothing else changed. -/
  same : ∀ j, 17 ≤ j → m.read j = m₀.read j
  /-- The rounds so far, and those that are left. -/
  work : m.rounds + left ≤ m₀.rounds + n

/-- A round that takes `k` bytes. -/
theorem Going.on {a : List UInt8} {v : Bytes} {n left i k b : Nat} {m₀ m m' : Mem w} {c : Prop}
    [Decidable c] {length : UInt64} (g : Going a v n m₀ (left + 1) i m)
    (hb : (a ++ v.slice 0 i).length / 64 = b)
    (full : c ↔ (a.length + i) % 64 + k = 64) (fits : (a.length + i) % 64 + k ≤ 64)
    (h : At (a ++ v.slice 0 (i + k)) b m')
    (same : ∀ j, 12 ≤ j → m'.read j = m.read j) (work : m'.rounds = m.rounds + 1)
    (hl : length = .ofNat (a.length + i + k)) :
    let m₁ := m'.put 12 length
    Going a v n m₀ left (i + k) (if c then compress m₁ else m₁) := by
  intro m₁
  have len : (a ++ v.slice 0 (i + k)).length = a.length + i + k := by
    rw [List.length_append, slice_length]; omega
  rw [List.length_append, slice_length] at hb
  have r : ∀ j, m₁.read j = if j = 12 then length else m'.read j := fun j => by simp [m₁]
  have at₁ : At (a ++ v.slice 0 (i + k)) b m₁ :=
    ⟨fun j hj => by rw [r, ite_eq_right (by omega)]; exact h.hash j hj,
      fun j hj => by rw [r, ite_eq_right (by omega)]; exact h.block j hj⟩
  have d := grown (c := c) at₁ (by rw [r, ite_eq_left rfl, len, hl]) (by omega) (by omega)
    (by rw [full]; omega)
  refine ⟨d.1, fun j hj => ?_, ?_⟩
  · rw [d.2.1 j hj, r, ite_eq_right (by omega), same j (by omega), g.same j hj]
  · rw [d.2.2]
    have w := g.work
    have w₁ : m₁.rounds = m'.rounds := rfl
    omega

theorem update_did {a : List UInt8} (t : Input n) {m : Mem w} (h : Held a m) :
    Going a t.view n.toNat m 0 n.toNat (update t m) := by
  have hn := n.toNat_lt
  unfold update
  refine loop_rule (w := w)
    (P := fun left i m' => i.toNat ≤ n.toNat ∧ n.toNat ≤ i.toNat + left ∧
      Going a t.view n.toNat m left i.toNat m')
    (Q := fun m' => Going a t.view n.toNat m 0 n.toNat m') (most := n) (x := 0) (m := m)
    ?_ ?_ ⟨by simp, by simp, ?_⟩
  · intro left i m' ⟨h1, h2, g⟩
    have lt : i < n ↔ i.toNat < n.toNat := UInt64.lt_iff_toNat_lt
    by_cases c : i.toNat < n.toNat
    · simp only [lt.mpr c, ite_true]
      have L := g.held.length
      have len : (a ++ t.view.slice 0 i.toNat).length = a.length + i.toNat := by
        rw [List.length_append, slice_length]
      have rest := g.held.rest
      have lw : m'.tick.word 12 = .ofNat (a.length + i.toNat) := by
        rw [Mem.word_eq, ← len, ← L]; rfl
      have lp : (m'.tick.word 12 &&& 63).toNat = (a.length + i.toNat) % 64 := by
        rw [lw, UInt64.toNat_and]
        show _ &&& (2 ^ 6 - 1) = _
        rw [Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_ofNat']; omega
      generalize hb : (a ++ t.view.slice 0 i.toNat).length / 64 = b at rest
      rw [lw] at lp ⊢
      generalize UInt64.ofNat (a.length + i.toNat) &&& 63 = p at lp ⊢
      have r : (p &&& 7).toNat = p.toNat % 8 := by
        rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 3
      have r0 : p &&& 7 = 0 ↔ p.toNat % 8 = 0 := by rw [← UInt64.toNat_inj, r]; rfl
      have r8 : 8 ≤ n - i ↔ i.toNat + 8 ≤ n.toNat := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]
        simp only [UInt64.toNat_ofNat]; omega
      have old : At (a ++ t.view.slice 0 i.toNat) b m'.tick := ⟨rest.hash, rest.block⟩
      by_cases e : p &&& 7 = 0 ∧ 8 ≤ n - i
      · simp only [e, and_self, ite_true]
        have e1 := r0.mp e.1
        have e2 := r8.mp e.2
        have d := eight_did old (by rw [len] at *; omega) (by omega) e1
          (slice_length t.view i.toNat 8) (eight_eq t e2)
        rw [List.append_assoc, ← slice_add] at d
        have i8 : (i + 8).toNat = i.toNat + 8 := by
          rw [UInt64.toNat_add]; simp only [UInt64.toNat_ofNat]; omega
        have g' := g.on (c := p = 56) (length := UInt64.ofNat (a.length + i.toNat) + 8) hb
          (by rw [← UInt64.toNat_inj, ← lp]; simp only [UInt64.toNat_ofNat]; omega) (by omega)
          d.1 d.2 ((Mem.rounds_put ..).trans (Mem.rounds_tick _)) (ofNat_add _ 8)
        by_cases f : p = 56
        · simp only [f, ite_true] at g' ⊢
          exact ⟨by omega, by omega, i8 ▸ g'⟩
        · simp only [f, ite_false] at g' ⊢
          exact ⟨by omega, by omega, i8 ▸ g'⟩
      · simp only [e, ite_false]
        have d := place_did old (p := p) (x := t.at i) (by rw [len] at *; omega) (by omega)
          (t.view.byte i.toNat) (at_eq t i)
        have one : t.view.slice i.toNat 1 = [t.view.byte i.toNat] := by simp [Bytes.slice]
        rw [List.append_assoc, ← one, ← slice_add] at d
        have i1 : (i + 1).toNat = i.toNat + 1 := by
          rw [UInt64.toNat_add]; simp only [UInt64.toNat_ofNat]; omega
        have g' := g.on (c := p = 63) (length := UInt64.ofNat (a.length + i.toNat) + 1) hb
          (by rw [← UInt64.toNat_inj, ← lp]; simp only [UInt64.toNat_ofNat]; omega) (by omega)
          d.1 d.2.1 (d.2.2.trans (Mem.rounds_tick _)) (ofNat_add _ 1)
        by_cases f : p = 63
        · simp only [f, ite_true] at g' ⊢
          exact ⟨by omega, by omega, i1 ▸ g'⟩
        · simp only [f, ite_false] at g' ⊢
          exact ⟨by omega, by omega, i1 ▸ g'⟩
    · simp only [mt lt.mp c, ite_false]
      rw [show n.toNat = i.toNat by omega]
      have work := g.work
      exact ⟨⟨⟨g.held.rest.hash, g.held.rest.block⟩, g.held.length⟩, g.same, by
        rw [Mem.rounds_tick]; omega⟩
  · intro i m' ⟨h1, h2, g⟩
    have e : n.toNat = i.toNat := by omega
    rw [e] at g ⊢
    exact g
  · refine ⟨by simpa [Bytes.slice] using h, fun j _ => rfl, ?_⟩
    exact Nat.le_refl _

/-! ## The end of a message -/

/-- The words of a held message are those that the specification names. -/
theorem Held.progress {l : List UInt8} {m : Mem w} (h : Held l m) :
    (List.range 13).map m.read = progress l := by
  have a := h.rest.hash
  have b := h.rest.block
  have b' := fun j hj => (b j hj).trans rfl
  simp only [List.range, List.range.loop, List.map, Spec.Sha256.progress, List.cons_append,
    List.nil_append, a 0 (by decide), a 1 (by decide), a 2 (by decide), a 3 (by decide),
    show m.read 4 = _ from b 0 (by decide), show m.read 5 = _ from b 1 (by decide),
    show m.read 6 = _ from b 2 (by decide), show m.read 7 = _ from b 3 (by decide),
    show m.read 8 = _ from b 4 (by decide), show m.read 9 = _ from b 5 (by decide),
    show m.read 10 = _ from b 6 (by decide), show m.read 11 = _ from b 7 (by decide), h.length]
  rfl

theorem finish_did {l : List UInt8} {m : Mem w} (h : Held l m) :
    (∀ i < 4, (finish m).read i = (digest l).word i) ∧
      (∀ j, 17 ≤ j → (finish m).read j = m.read j) ∧ (finish m).rounds = m.rounds := by
  have lw : m.word 12 = .ofNat l.length := by rw [Mem.word_eq]; exact h.length
  have lp : (UInt64.ofNat l.length &&& 63).toNat = l.length % 64 := by
    rw [UInt64.toNat_and]
    show _ &&& (2 ^ 6 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_ofNat']; omega
  have rest := h.rest
  unfold finish
  simp only
  rw [lw]
  generalize UInt64.ofNat l.length &&& 63 = p at lp ⊢
  have d := place_did rest (p := p) (x := 0x80) (by omega) (by omega) 0x80 rfl
  have p56 : 56 ≤ p ↔ 56 ≤ l.length % 64 := by rw [UInt64.le_iff_toNat_le, lp]; rfl
  have len : (l ++ [(0x80 : UInt8)]).length = l.length + 1 := by simp
  have pl := pad_length l
  -- The block that the length goes into.
  have two : ∃ c, At (l ++ [0x80]) c (if 56 ≤ p then compress (place m p 0x80) else place m p 0x80) ∧
      (pad l).length = 64 * c + 64 ∧ l.length + 1 ≤ 64 * c + 56 ∧
      (∀ j, 17 ≤ j → (if 56 ≤ p then compress (place m p 0x80) else place m p 0x80).read j = m.read j) ∧
      (if 56 ≤ p then compress (place m p 0x80) else place m p 0x80).rounds =
        m.rounds := by
    by_cases c : 56 ≤ p
    · have c' := p56.mp c
      have e := d.1.next (by rw [len]; omega)
      rw [ite_eq_right (by omega)] at pl
      refine ⟨l.length / 64 + 1, ?_, by omega, by omega, fun j hj => ?_, ?_⟩
      · rw [ite_eq_left c]; exact e.1
      · rw [ite_eq_left c, e.2.1 j (by omega), d.2.1 j (by omega)]
      · rw [ite_eq_left c, e.2.2, d.2.2]
    · have c' := mt p56.mpr c
      rw [ite_eq_left (by omega)] at pl
      refine ⟨l.length / 64, ?_, by omega, by omega, fun j hj => ?_, ?_⟩
      · rw [ite_eq_right c]; exact d.1
      · rw [ite_eq_right c, d.2.1 j (by omega)]
      · rw [ite_eq_right c, d.2.2]
  generalize (if 56 ≤ p then compress (place m p 0x80) else place m p 0x80) = m₁ at two ⊢
  obtain ⟨c, at₁, total, room, same, work⟩ := two
  -- What is padded is this message, zeros and the length.
  have front : ∀ i < 64 * c + 56, (l ++ [0x80]).getD i 0 = (pad l).getD i 0 := by
    intro i hi
    rw [pad_getD, getD_append]
    by_cases x : i < l.length
    · rw [ite_eq_left x, dite_eq_left x]; simp [List.getD_eq_getElem?_getD, x]
    · rw [ite_eq_right x, dite_eq_right x]
      by_cases y : i = l.length
      · rw [ite_eq_left y, y, Nat.sub_self]; rfl
      · rw [ite_eq_right y, ite_eq_left (by omega), getD_past (by simp only [List.length_singleton]; omega)]
  have last : UInt64.ofNat l.length <<< 3 = pairAt (pad l) (64 * c + 56) := by
    rw [← UInt64.toNat_inj, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
    unfold pairAt
    rw [pair_wordAt]
    have b : ∀ j < 8, ((pad l).getD (64 * c + 56 + j) 0).toNat =
        8 * l.length % 2 ^ 64 / 2 ^ (8 * (7 - j)) % 256 := by
      intro j hj
      rw [pad_getD, dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), show 64 * c + 56 + j + 8 - (pad l).length = j by omega]
      unfold lengthByte
      rw [UInt8.toNat_ofNat']
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases this with e | e | e | e | e | e | e | e <;> subst e <;>
        simp only [Nat.reduceSub, Nat.reduceMul, Nat.reducePow] <;> omega
    simp only [b 0 (by decide), b 1 (by decide), b 2 (by decide), b 3 (by decide), b 4 (by decide),
      b 5 (by decide), b 6 (by decide), b 7 (by decide)]
    rw [← split_bytes (Nat.mod_lt _ (by decide))]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have at₂ : At (pad l) c (m₁.put 11 (UInt64.ofNat l.length <<< 3)) := by
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · rw [Mem.read_put, ite_eq_right (by simp only [UInt64.toNat_ofNat]; omega), at₁.hash i hi,
        absorbed_congr fun k hk => front k (by omega)]
    · rw [Mem.read_put]
      by_cases e : j = 7
      · subst e; rw [ite_eq_left (by decide), last]
      · rw [ite_eq_right (by simp only [UInt64.toNat_ofNat]; omega), at₁.block j hj]
        exact pairAt_congr fun k hk => front _ (by omega)
  have f := at₂.next (by omega)
  have same₂ : ∀ j, 17 ≤ j → (m₁.put 11 (UInt64.ofNat l.length <<< 3)).read j = m.read j := by
    intro j hj
    rw [Mem.read_put, ite_eq_right (by simp only [UInt64.toNat_ofNat]; omega), same j hj]
  have work₂ : (m₁.put 11 (UInt64.ofNat l.length <<< 3)).rounds = m₁.rounds := Mem.rounds_put ..
  generalize m₁.put 11 (UInt64.ofNat l.length <<< 3) = m₂ at f same₂ work₂ ⊢
  generalize compress m₂ = m₃ at f ⊢
  have dig : digest l = absorbed (pad l) (c + 1) := by
    unfold digest
    rw [total, show (64 * c + 64) / 64 = c + 1 by omega]
  have o := output_eq (digest l)
  have hs := f.1.hash
  rw [← dig] at hs
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hs 0 (by decide), hs 1 (by decide),
    hs 2 (by decide), hs 3 (by decide), o]
  refine ⟨fun i hi => ?_, fun j hj => ?_, ?_⟩
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with e | e | e | e <;> subst e <;> simp
  · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    iterate 4 rw [ite_eq_right (by omega)]
    rw [f.2.1 j (by omega), same₂ j hj]
  · simp only [Mem.rounds_put]
    rw [f.2.2, work₂, work]

/-! ## The linked calls -/

/-- Words that hold what the core remembers of a message, and anything after it. -/
def holding (l : List UInt8) (others : Nat → UInt64) (j : Nat) : UInt64 :=
  if j < 13 then (progress l).getD j 0 else others j

theorem holding_held (s : Sizes) (l : List UInt8) (others : Nat → UInt64) :
    Held l (s.mem (holding l others)) := by
  have r : ∀ j < 13, (s.mem (holding l others)).read j = (progress l).getD j 0 := fun j hj => by
    rw [s.mem_read _ (by omega)]; exact ite_eq_left hj
  refine ⟨⟨fun i hi => ?_, fun j hj => ?_⟩, r 12 (by decide)⟩
  · rw [r i (by omega)]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with e | e | e | e <;> subst e <;> rfl
  · rw [r _ (by omega)]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with e | e | e | e | e | e | e | e <;> subst e <;> rfl

theorem start_did (m : Mem w) :
    Held [] (startCall w m) ∧ (∀ j, 17 ≤ j → (startCall w m).read j = m.read j) ∧
      (startCall w m).rounds = m.rounds := by
  have r : ∀ j < 13, (startCall w m).read j = (progress []).getD j 0 := by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨
        j = 11 ∨ j = 12 := by omega
    unfold startCall
    simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rcases this with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;>
      simp only [Nat.reduceEqDiff, Nat.succ_ne_zero, Nat.zero_ne_add_one, ite_true, ite_false] <;> decide
  refine ⟨⟨⟨fun i hi => ?_, fun j hj => ?_⟩, r 12 (by decide)⟩, fun j hj => ?_, rfl⟩
  · rw [r i (by omega)]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with e | e | e | e <;> subst e <;> rfl
  · rw [r _ (by omega)]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with e | e | e | e | e | e | e | e <;> subst e <;> rfl
  · unfold startCall
    simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    iterate 13 rw [ite_eq_right (by omega)]

/-- The linked call `lean_boot_sha256_start` beside its specification. Its input is what the words held. -/
noncomputable def starter : LeanBoot.Core Sizes (Nat → UInt64) (List UInt64) where
  specification _ _ := progress []
  running s i := (List.range 13).map (startCall s.words (s.mem i)).read
  rounds s i := (startCall s.words (s.mem i)).rounds
  budget _ := 0

theorem starter_kept : starter.Promise where
  equal s i := (start_did (s.mem i)).1.progress
  bounded s i := Nat.le_of_eq ((start_did (s.mem i)).2.2.trans (s.mem_rounds _))

/-- The linked call `lean_boot_sha256_update` beside its specification. Its input is the message so far,
which the words hold, the bytes to go on with, and what the other words hold. -/
noncomputable def adder :
    LeanBoot.Core Sizes (List UInt8 × (Nat → UInt8) × (Nat → UInt64)) (List UInt64) where
  specification s i := progress (i.1 ++ (bytes s.bytes.toNat i.2.1).slice 0 s.bytes.toNat)
  running s i := (List.range 13).map
    (updateCall s.bytes s.words (input s.bytes i.2.1) (s.mem (holding i.1 i.2.2))).read
  rounds s i :=
    (updateCall s.bytes s.words (input s.bytes i.2.1) (s.mem (holding i.1 i.2.2))).rounds
  budget s := s.bytes.toNat

theorem adder_kept : adder.Promise where
  equal s i := by
    have g := (update_did (input s.bytes i.2.1) (holding_held s i.1 i.2.2)).held.progress
    rw [input_view] at g
    exact g
  bounded s i := by
    have g := (update_did (input s.bytes i.2.1) (holding_held s i.1 i.2.2)).work
    have z : (s.mem (holding i.1 i.2.2)).rounds = 0 := s.mem_rounds _
    rw [z] at g
    show (update _ _).rounds ≤ s.bytes.toNat
    omega

theorem finish_kept {l : List UInt8} {m : Mem w} (h : Held l m) (z : m.rounds = 0) :
    (List.range 4).map (finishCall w m).read = (List.range 4).map (digest l).word ∧
      (finishCall w m).rounds = 0 := by
  have d := finish_did h
  rw [z] at d
  unfold finishCall
  exact ⟨List.map_congr_left fun j hj => d.1 j (List.mem_range.mp hj), d.2.2⟩

/-- The linked call `lean_boot_sha256_finish` beside its specification. Its input is the message, which the
words hold, and what the other words hold. -/
noncomputable def ender : LeanBoot.Core Sizes (List UInt8 × (Nat → UInt64)) (List UInt64) where
  specification _ i := (List.range 4).map (digest i.1).word
  running s i := (List.range 4).map (finishCall s.words (s.mem (holding i.1 i.2))).read
  rounds s i := (finishCall s.words (s.mem (holding i.1 i.2))).rounds
  budget _ := 0

theorem ender_kept : ender.Promise where
  equal s i := by
    have k := finish_kept (holding_held s i.1 i.2) (s.mem_rounds _)
    simp only [ender]
    exact k.1
  bounded s i := by
    have k := finish_kept (holding_held s i.1 i.2) (s.mem_rounds _)
    simp only [ender]
    exact Nat.le_of_eq k.2

end LeanBoot.Core.Sha256

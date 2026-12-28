-- SPDX-License-Identifier: MIT
import LeanBoot.HashList.Refinement
import LeanBoot.Sha256.Refinement
import LeanBoot.SlhDsa.Impl
import LeanBoot.SlhDsa.Spec

/-!
# Signatures: the core keeps its promise

A hash is followed as a message that grows, by what is proved of the core for SHA-256. What the other words hold is
said by functions that read a node, 16 bytes, from two words.
-/

namespace LeanBoot.Core.SlhDsa

open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Core.Sha256 (Held At pairs place_did grown finish_did start_did place compress finish startCall slice_getD
  slice_length)
open LeanSha256.Spec (digest absorbed)
open LeanBoot.Spec.SlhDsa (number toInt part short Address)
open Mem (word put)

variable {n w : UInt64}

/-! ## Bytes and words -/

/-- The 8 bytes of a word, the lowest first. -/
def little (v : UInt64) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (v.toNat / 256 ^ i)

theorem little_length (v : UInt64) : (little v).length = 8 := by simp [little]

theorem little_getD (v : UInt64) {i : Nat} (h : i < 8) :
    ((little v).getD i 0).toNat = v.toNat / 256 ^ i % 256 := by
  simp [little, List.getD_eq_getElem?_getD, h]

theorem little_inj {a b : UInt64} (h : little a = little b) : a = b := by
  have e : ∀ i < 8, a.toNat / 256 ^ i % 256 = b.toNat / 256 ^ i % 256 := fun i hi => by
    rw [← little_getD a hi, ← little_getD b hi, h]
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide)
  have e3 := e 3 (by decide); have e4 := e 4 (by decide); have e5 := e 5 (by decide)
  have e6 := e 6 (by decide); have e7 := e 7 (by decide)
  have ha := a.toNat_lt; have hb := b.toNat_lt
  simp only [Nat.reducePow] at e0 e1 e2 e3 e4 e5 e6 e7
  rw [← UInt64.toNat_inj]
  omega

/-- Eight bytes, as SHA-256 leaves them in a word. -/
theorem little_of {l : List UInt8} (h : l.length = 8) :
    little (UInt64.ofNat (l.foldr (fun b n => b.toNat + 256 * n) 0)) = l := by
  match l, h with
  | [a, b, c, d, e, f, g, i], _ =>
    have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
    have he := e.toNat_lt; have hf := f.toNat_lt; have hg := g.toNat_lt; have hi := i.toNat_lt
    simp only [List.foldr, little, List.range, List.range.loop, List.map, List.cons.injEq, and_true,
      ← UInt8.toNat_inj, UInt8.toNat_ofNat', UInt64.toNat_ofNat', Nat.reducePow]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## A message that grows -/

/-- The memory holds the message `l`. The words from 17 on are `f`. A hash has made 32 rounds for each block, and `r`
counts the one that is still to come. -/
structure Msg (l : List UInt8) (f : Nat → UInt64) (r : Nat) (m : Mem w) : Prop where
  /-- The message. -/
  held : Held l m
  /-- The other words. -/
  same : ∀ j, 17 ≤ j → m.read j = f j
  /-- The rounds. -/
  work : m.rounds + 32 = r + 32 * (l.length / 64)

variable {l : List UInt8} {f : Nat → UInt64} {r : Nat} {m : Mem w}

theorem byte_did (h : Msg l f r m) {b : UInt64} {y : UInt8} (e : b.toNat = y.toNat) :
    Msg (l ++ [y]) f r (byte m b) := by
  have lw : word m 12 = .ofNat l.length := by rw [Mem.word_eq]; exact h.held.length
  have lp : (UInt64.ofNat l.length &&& 63).toNat = l.length % 64 := by
    rw [UInt64.toNat_and]
    show _ &&& (2 ^ 6 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_ofNat']; omega
  have len : (l ++ [y]).length = l.length + 1 := by simp
  unfold byte
  simp only
  rw [lw]
  have full : UInt64.ofNat l.length &&& 63 = 63 ↔ l.length % 64 = 63 := by
    rw [← UInt64.toNat_inj, lp]; rfl
  generalize UInt64.ofNat l.length &&& 63 = p at lp full ⊢
  have d := place_did h.held.rest (p := p) (x := b) (by omega) (by omega) y e
  generalize place m p b = m₁ at d ⊢
  have q : ∀ j, (m₁.put 12 (UInt64.ofNat l.length + 1)).read j =
      if j = 12 then UInt64.ofNat l.length + 1 else m₁.read j := fun j => by simp
  have q' : (m₁.put 12 (UInt64.ofNat l.length + 1)).rounds = m₁.rounds := rfl
  generalize m₁.put 12 (UInt64.ofNat l.length + 1) = m₂ at q q' ⊢
  have at₂ : At (l ++ [y]) (l.length / 64) m₂ :=
    ⟨fun j hj => by rw [q, ite_eq_right (by omega)]; exact d.1.hash j hj,
      fun j hj => by rw [q, ite_eq_right (by omega)]; exact d.1.block j hj⟩
  have g := grown (c := p = 63) at₂
    (by rw [q, ite_eq_left rfl, len]; exact Sha256.ofNat_add l.length 1) (by omega) (by omega)
    (by rw [full]; omega)
  refine ⟨g.1, fun j hj => ?_, ?_⟩
  · rw [g.2.1 j hj, q, ite_eq_right (by omega), d.2.1 j (by omega), h.same j hj]
  · rw [g.2.2, q', d.2.2, len]
    have := h.work
    by_cases c : p = 63
    · have := full.mp c
      rw [ite_eq_left c]; omega
    · have := mt full.mpr c
      rw [ite_eq_right c]; omega

theorem masked (v : UInt64) (i : Nat) {s : UInt64} (hs : s.toNat = 8 * i) (hi : i < 8) :
    (v >>> s &&& 255).toNat = (UInt8.ofNat (v.toNat / 256 ^ i)).toNat := by
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hs, UInt8.toNat_ofNat']
  show _ &&& (2 ^ 8 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (a := 8 * i) (by omega), Nat.pow_mul]

theorem masked0 (v : UInt64) : (v &&& 255).toNat = (UInt8.ofNat (v.toNat / 256 ^ 0)).toNat := by
  rw [UInt64.toNat_and, UInt8.toNat_ofNat', Nat.pow_zero, Nat.div_one]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem feed_did (h : Msg l f r m) (v : UInt64) : Msg (l ++ little v) f r (feed m v) := by
  have h := byte_did h (masked0 v)
  have h := byte_did h (masked v 1 (s := 8) rfl (by decide))
  have h := byte_did h (masked v 2 (s := 16) rfl (by decide))
  have h := byte_did h (masked v 3 (s := 24) rfl (by decide))
  have h := byte_did h (masked v 4 (s := 32) rfl (by decide))
  have h := byte_did h (masked v 5 (s := 40) rfl (by decide))
  have h := byte_did h (masked v 6 (s := 48) rfl (by decide))
  have h := byte_did h (masked v 7 (s := 56) rfl (by decide))
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  exact h

theorem four_did (h : Msg l f r m) (v : UInt64) : Msg (l ++ number v.toNat 4) f r (four m v) := by
  have h := byte_did h (masked v 3 (s := 24) rfl (by decide))
  have h := byte_did h (masked v 2 (s := 16) rfl (by decide))
  have h := byte_did h (masked v 1 (s := 8) rfl (by decide))
  have h := byte_did h (masked0 v)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  exact h

theorem number_eight (v : UInt64) : number (v >>> 32).toNat 4 ++ number v.toNat 4 = number v.toNat 8 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  simp only [number, List.range, List.range.loop, List.map, List.cons_append, List.nil_append, Nat.div_div_eq_div_mul,
    UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul]

/-! ## Hashes -/

/-- The node in words `i` and `i + 1`. -/
noncomputable def node (m : Mem w) (i : Nat) : List UInt8 := little (m.read i) ++ little (m.read (i + 1))

theorem node_length (m : Mem w) (i : Nat) : (node m i).length = 16 := by simp [node, little_length]

/-- The words have what is the same for each hash of a tree. -/
def Ready (seed : List UInt8) (m : Mem w) : Prop :=
  seed.length = 16 ∧ ∀ i < 4, m.read (17 + i) = pairs (absorbed (seed ++ List.replicate 48 0) 1) i

variable {seed : List UInt8}

theorem opened_did (h : Ready seed m) (m' : Mem w)
    (e : ∀ j, m'.read j = if j < 4 then m.read (17 + j) else if j < 12 then 0 else if j = 12 then 64 else m.read j)
    (z : m'.rounds = m.rounds) : Msg (seed ++ List.replicate 48 0) m.read m.rounds m' := by
  have len : (seed ++ List.replicate 48 (0 : UInt8)).length = 64 := by simp [h.1]
  refine ⟨⟨⟨fun i hi => ?_, fun j hj => ?_⟩, ?_⟩, fun j hj => ?_, ?_⟩
  · rw [len, e, ite_eq_left hi, h.2 i hi]
  · rw [len, e, ite_eq_right (by omega), ite_eq_left (by omega), Sha256.pairAt_past (by omega)]
  · rw [len, e]; rfl
  · rw [e, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [len, z]

theorem start_msg (h : Ready seed m) (layer tree kind pair second third : UInt64) :
    Msg (seed ++ List.replicate 48 0 ++
      (Address.mk layer.toNat tree.toNat kind.toNat pair.toNat second.toNat third.toNat).bytes)
      m.read m.rounds (start m layer tree kind pair second third) := by
  unfold start
  simp only
  generalize hm : (put _ 12 64 : Mem w) = m₁
  have o := opened_did h m₁ (by
    intro j
    rw [← hm]
    by_cases c : j < 13
    · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨
        j = 11 ∨ j = 12 := by omega
      rcases this with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;> simp
    · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      iterate 13 rw [ite_eq_right (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]) (by rw [← hm]; rfl)
  clear hm
  have o := byte_did o (masked0 layer)
  have o := four_did o (tree >>> 32)
  have o := four_did o tree
  have o := byte_did o (masked0 kind)
  have o := four_did o pair
  have o := four_did o second
  have o := four_did o third
  have e : Address.bytes ⟨layer.toNat, tree.toNat, kind.toNat, pair.toNat, second.toNat, third.toNat⟩ =
      [UInt8.ofNat (layer.toNat / 256 ^ 0)] ++ (number (tree >>> 32).toNat 4 ++ number tree.toNat 4) ++
        [UInt8.ofNat (kind.toNat / 256 ^ 0)] ++ number pair.toNat 4 ++ number second.toNat 4 ++
          number third.toNat 4 := by
    rw [number_eight]; rfl
  rw [e]
  simp only [List.append_assoc] at o ⊢
  exact o

/-- What a step leaves alone: the words from 17 on but the two that are worked on. -/
def Kept (m m' : Mem w) : Prop := ∀ j, 17 ≤ j → j ≠ 23 → j ≠ 24 → m'.read j = m.read j

theorem Kept.trans {a b c : Mem w} (h : Kept a b) (h' : Kept b c) : Kept a c :=
  fun j x y z => (h' j x y z).trans (h j x y z)

theorem Kept.ready {m' : Mem w} (k : Kept m m') (h : Ready seed m) : Ready seed m' :=
  ⟨h.1, fun i hi => by rw [k _ (by omega) (by omega) (by omega), h.2 i hi]⟩

theorem word_bytes (s : LeanSha256.Spec.State) :
    little (s.word 0) ++ little (s.word 1) = s.bytes.take 16 ∧
      little (s.word 2) ++ little (s.word 3) = s.bytes.drop 16 := by
  have len : s.bytes.length = 32 := by
    simp [LeanSha256.Spec.State.bytes, LeanSha256.Spec.State.words, List.range, List.range.loop]
  have e : ∀ i < 4, little (s.word i) = (s.bytes.drop (8 * i)).take 8 := fun i hi =>
    little_of (by rw [List.length_take, List.length_drop, len]; omega)
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
  constructor
  · rw [Nat.mul_zero, List.drop_zero]
    exact (List.take_add (i := 8) (j := 8)).symm
  · have := (List.take_add (l := s.bytes.drop 16) (i := 8) (j := 8)).symm
    rw [List.drop_drop] at this
    rw [show 8 * 2 = 16 from rfl, show 8 * 3 = 16 + 8 from rfl, this, List.take_of_length_le (by simp [len])]

theorem close_did (h : Msg l f r m) : node (close m) 23 = (digest l).bytes.take 16 ∧
    (∀ j, 17 ≤ j → j ≠ 23 → j ≠ 24 → (close m).read j = f j) ∧
      (close m).rounds + 32 = r + 32 * ((l.length + 72) / 64) := by
  have d := finish_did h.held
  unfold close
  generalize finish m = m₁ at d ⊢
  simp only
  refine ⟨?_, fun j a b c => ?_, ?_⟩
  · rw [← (word_bytes _).1, ← d.1 0 (by decide), ← d.1 1 (by decide)]
    simp [node]
  · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [ite_eq_right c, ite_eq_right b, d.2.1 j a, h.same j a]
  · have := h.work
    simp only [Mem.rounds_put]
    rw [d.2.2]
    split <;> omega

theorem address_length (x : Address) : x.bytes.length = 22 := by simp [Address.bytes, number]

/-- A hash whose data have come after `start`. -/
theorem hashed {x : Address} {data : List UInt8} (hs : seed.length = 16)
    (h : Msg (seed ++ List.replicate 48 0 ++ x.bytes ++ data) f r m) :
    node (close m) 23 = short seed x data ∧
      (∀ j, 17 ≤ j → j ≠ 23 → j ≠ 24 → (close m).read j = f j) ∧
        (close m).rounds = r + 32 * ((data.length + 94) / 64) := by
  have d := close_did h
  refine ⟨by rw [d.1]; unfold short; rw [List.append_assoc _ x.bytes], d.2.1, ?_⟩
  have := d.2.2
  simp only [List.length_append, List.length_replicate, address_length, hs] at this
  omega

theorem once_did (h : Ready seed m) (layer tree kind pair second third : UInt64) :
    node (once m layer tree kind pair second third) 23 =
      short seed ⟨layer.toNat, tree.toNat, kind.toNat, pair.toNat, second.toNat, third.toNat⟩ (node m 23) ∧
    Kept m (once m layer tree kind pair second third) ∧
      (once m layer tree kind pair second third).rounds = m.rounds + 32 := by
  have s := start_msg h layer tree kind pair second third
  unfold once
  simp only
  generalize start m layer tree kind pair second third = m₁ at s ⊢
  have a := feed_did s (word m₁ 23)
  have a := feed_did a (word (feed m₁ (word m₁ 23)) 24)
  rw [List.append_assoc _ (little _)] at a
  have e : little (word m₁ 23) ++ little (word (feed m₁ (word m₁ 23)) 24) = node m 23 := by
    rw [Mem.word_eq, Mem.word_eq, (feed_did s _).same _ (by decide), s.same _ (by decide)]; rfl
  rw [e] at a
  have d := hashed h.1 a
  rw [node_length] at d
  exact d

/-! ## The signature -/

/-- The signature is the first bytes of the input. -/
noncomputable def signature (t : Input n) : List UInt8 := t.view.slice 0 7856

theorem long_did (t : Input n) (i : UInt64) (h : i.toNat + 8 ≤ 2 ^ 64) :
    little (long t i) = t.view.slice i.toNat 8 := by
  have e := HashList.long_eq t i h
  refine List.ext_getElem (by rw [little_length, slice_length]) fun k h1 _ => ?_
  rw [little_length] at h1
  have c := (HashList.little8_iff t.view i.toNat (long t i)).mp e.symm k h1
  simp [little, Bytes.slice, c]

theorem part_did (t : Input n) (p : UInt64) (h : p.toNat < 491) :
    little (long t (16 * p)) ++ little (long t (16 * p + 8)) = part (signature t) p.toNat := by
  have e : (16 * p).toNat = 16 * p.toNat := by
    rw [UInt64.toNat_mul]; simp only [UInt64.toNat_ofNat]; omega
  have e' : (16 * p + 8).toNat = 16 * p.toNat + 8 := by
    rw [UInt64.toNat_add, e]; simp only [UInt64.toNat_ofNat]; omega
  rw [long_did t _ (by omega), long_did t _ (by omega), e, e']
  refine List.ext_getElem (by simp [part, signature, Bytes.slice]; omega) fun k h1 _ => ?_
  simp only [Bytes.slice, List.length_append, List.length_map, List.length_range] at h1
  simp only [part, signature, Bytes.slice, List.getElem_append, List.getElem_take, List.getElem_drop,
    List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  split
  · rw [Nat.zero_add]
  · rw [Nat.zero_add]; congr 1; omega

theorem take_did (t : Input n) (m : Mem w) (p : UInt64) (h : p.toNat < 491) :
    node (take t m p) 23 = part (signature t) p.toNat ∧ Kept m (take t m p) ∧ (take t m p).rounds = m.rounds := by
  refine ⟨?_, fun j a b c => ?_, rfl⟩
  · rw [← part_did t p h]; simp [node, take]
  · simp [take, b, c]

/-! ## Chains and trees -/

theorem next (x : UInt64) (h : x.toNat < 2 ^ 32) : (x + 1).toNat = x.toNat + 1 := by
  rw [UInt64.toNat_add]; simp only [UInt64.toNat_ofNat]; omega

theorem chain_did (h : Ready seed m) (layer tree leaf number : UInt64) {first : UInt64} (hf : first.toNat ≤ 15) :
    node (chain m layer tree leaf number first) 23 =
      Spec.SlhDsa.chain seed ⟨layer.toNat, tree.toNat, 0, leaf.toNat, number.toNat, 0⟩ first.toNat (node m 23)
        (15 - first.toNat) ∧
    Kept m (chain m layer tree leaf number first) ∧
      (chain m layer tree leaf number first).rounds = m.rounds + 33 * (15 - first.toNat) := by
  have most : (15 - first).toNat = 15 - first.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hf)]; rfl
  unfold chain
  refine loop_rule (w := w)
    (P := fun left k m' => k.toNat + left = 15 ∧ first.toNat ≤ k.toNat ∧ node m' 23 =
      Spec.SlhDsa.chain seed ⟨layer.toNat, tree.toNat, 0, leaf.toNat, number.toNat, 0⟩ first.toNat (node m 23)
        (k.toNat - first.toNat) ∧ Kept m m' ∧ m'.rounds = m.rounds + 33 * (k.toNat - first.toNat))
    (Q := fun m' => node m' 23 = _ ∧ Kept m m' ∧ m'.rounds = _) ?_ ?_ ?_
  · intro left k m' ⟨a, b, c, d, e⟩
    have o := once_did (m := m'.tick) (d.ready h) layer tree 0 leaf number k
    have k1 := next k (by omega)
    refine ⟨by omega, by omega, ?_, d.trans o.2.1, ?_⟩
    · rw [o.1, k1, show k.toNat + 1 - first.toNat = (k.toNat - first.toNat) + 1 by omega, Spec.SlhDsa.chain,
        ← c, show first.toNat + (k.toNat - first.toNat) = k.toNat by omega]
      rfl
    · rw [o.2.2, Mem.rounds_tick, e, k1]; omega
  · intro k m' ⟨a, _, c, d, e⟩
    rw [show 15 - first.toNat = k.toNat - first.toNat by omega]
    exact ⟨c, d, e⟩
  · rw [most, Nat.sub_self]
    exact ⟨by omega, Nat.le_refl _, rfl, fun _ _ _ _ => rfl, rfl⟩

theorem shifted (x k : UInt64) (h : k.toNat < 64) : (x >>> k).toNat = x.toNat / 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]

theorem odd_iff (x : UInt64) : x &&& 1 = 0 ↔ x.toNat % 2 = 0 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and]
  show _ &&& (2 ^ 1 - 1) = _ ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Iff.rfl

theorem both_did (h : Msg l f r m) (x y : UInt64) :
    Msg (l ++ (little x ++ little y)) f r (feed (feed m x) y) := by
  rw [← List.append_assoc]; exact feed_did (feed_did h x) y

/-- One step up a tree. -/
def rise (t : Input n) (m : Mem w) (first layer tree kind pair index k : UInt64) : Mem w :=
  let m := start m layer tree kind pair (k + 1) (index >>> (k + 1))
  let x := long t (16 * (first + k))
  let y := long t (16 * (first + k) + 8)
  let m := if index >>> k &&& 1 = 0 then
      let m := feed m (word m 23)
      let m := feed m (word m 24)
      feed (feed m x) y
    else
      let m := feed (feed m x) y
      let m := feed m (word m 23)
      feed m (word m 24)
  close m

theorem rise_did (h : Ready seed m) (t : Input n) (first layer tree kind pair index k : UInt64) (hk : k.toNat < 32)
    (hp : first.toNat + k.toNat < 491) :
    node (rise t m first layer tree kind pair index k) 23 =
      short seed ⟨layer.toNat, tree.toNat, kind.toNat, pair.toNat, k.toNat + 1, index.toNat / 2 ^ (k.toNat + 1)⟩
        (if index.toNat / 2 ^ k.toNat % 2 = 0 then node m 23 ++ part (signature t) (first.toNat + k.toNat)
          else part (signature t) (first.toNat + k.toNat) ++ node m 23) ∧
    Kept m (rise t m first layer tree kind pair index k) ∧
      (rise t m first layer tree kind pair index k).rounds = m.rounds + 32 := by
  have k1 := next k (by omega)
  have fk : (first + k).toNat = first.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
  have s := start_msg h layer tree kind pair (k + 1) (index >>> (k + 1))
  have p := part_did t (first + k) (by omega)
  rw [shifted _ _ (by omega), k1] at s
  rw [fk] at p
  have len : (part (signature t) (first.toNat + k.toNat)).length = 16 := by
    rw [← p, List.length_append, little_length, little_length]
  have o : index >>> k &&& 1 = 0 ↔ index.toNat / 2 ^ k.toNat % 2 = 0 := by
    rw [odd_iff, shifted _ _ (by omega)]
  unfold rise
  simp only
  generalize start m layer tree kind pair (k + 1) (index >>> (k + 1)) = m₁ at s ⊢
  generalize long t (16 * (first + k)) = x at p ⊢
  generalize long t (16 * (first + k) + 8) = y at p ⊢
  by_cases c : index.toNat / 2 ^ k.toNat % 2 = 0
  · rw [ite_eq_left (o.mpr c), ite_eq_left c]
    have b := both_did (both_did s (word m₁ 23) (word (feed m₁ (word m₁ 23)) 24)) x y
    rw [p,
      show little (word m₁ 23) ++ little (word (feed m₁ (word m₁ 23)) 24) = node m 23 by
        rw [Mem.word_eq, Mem.word_eq, (feed_did s _).same _ (by decide), s.same _ (by decide)]; rfl,
      List.append_assoc _ (node m 23)] at b
    have d := hashed h.1 b
    rw [List.length_append, node_length, len] at d
    exact d
  · rw [ite_eq_right (mt o.mp c), ite_eq_right c]
    have a := both_did s x y
    generalize feed (feed m₁ x) y = m₂ at a ⊢
    have b := both_did a (word m₂ 23) (word (feed m₂ (word m₂ 23)) 24)
    rw [
      show little (word m₂ 23) ++ little (word (feed m₂ (word m₂ 23)) 24) = node m 23 by
        rw [Mem.word_eq, Mem.word_eq, (feed_did a _).same _ (by decide), a.same _ (by decide)]; rfl,
      p, List.append_assoc _ (part _ _)] at b
    have d := hashed h.1 b
    rw [List.length_append, node_length, len] at d
    exact d

theorem climb_did (h : Ready seed m) (t : Input n) (height first layer tree kind pair index : UInt64)
    (hh : height.toNat < 32) (hp : first.toNat + height.toNat ≤ 491) {b c : Nat} :
    node (climb t m height first layer tree kind pair index) 23 =
      Spec.SlhDsa.climb seed ⟨layer.toNat, tree.toNat, kind.toNat, pair.toNat, b, c⟩ index.toNat
        (fun k => part (signature t) (first.toNat + k)) (node m 23) height.toNat ∧
    Kept m (climb t m height first layer tree kind pair index) ∧
      (climb t m height first layer tree kind pair index).rounds = m.rounds + 33 * height.toNat := by
  show node (loop height 0 m fun k m => .again (k + 1) (rise t m first layer tree kind pair index k)) 23 = _ ∧
    Kept m (loop height 0 m fun k m => .again (k + 1) (rise t m first layer tree kind pair index k)) ∧
      (loop height 0 m fun k m => .again (k + 1) (rise t m first layer tree kind pair index k)).rounds = _
  refine loop_rule (w := w)
    (P := fun left k m' => k.toNat + left = height.toNat ∧ node m' 23 =
      Spec.SlhDsa.climb seed ⟨layer.toNat, tree.toNat, kind.toNat, pair.toNat, b, c⟩ index.toNat
        (fun k => part (signature t) (first.toNat + k)) (node m 23) k.toNat ∧ Kept m m' ∧
          m'.rounds = m.rounds + 33 * k.toNat)
    (Q := fun m' => node m' 23 = _ ∧ Kept m m' ∧ m'.rounds = _) ?_ ?_ ?_
  · intro left k m' ⟨a, c, d, e⟩
    have o := rise_did (m := m'.tick) (d.ready h) t first layer tree kind pair index k (by omega) (by omega)
    have k1 := next k (by omega)
    refine ⟨by omega, ?_, d.trans o.2.1, ?_⟩
    · rw [o.1, k1, Spec.SlhDsa.climb, ← c]; rfl
    · rw [o.2.2, Mem.rounds_tick, e, k1]; omega
  · intro k m' ⟨a, c, d, e⟩
    rw [show height.toNat = k.toNat by omega]
    exact ⟨c, d, e⟩
  · exact ⟨Nat.zero_add _, rfl, fun _ _ _ _ => rfl, rfl⟩

/-! ## Numbers in bytes -/

theorem toInt_append (a b : List UInt8) : toInt (a ++ b) = toInt a * 256 ^ b.length + toInt b := by
  have go : ∀ (b : List UInt8) (x : Nat), b.foldl (fun n b => 256 * n + b.toNat) x =
      x * 256 ^ b.length + b.foldl (fun n b => 256 * n + b.toNat) 0 := by
    intro b
    induction b with
    | nil => intro x; simp
    | cons c b ih =>
      intro x
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, ih (256 * 0 + c.toNat), Nat.pow_succ, Nat.mul_zero, Nat.zero_add, Nat.add_mul, Nat.add_assoc,
        Nat.mul_comm 256 x, Nat.mul_assoc x, Nat.mul_comm 256]
  unfold toInt
  rw [List.foldl_append, go]

theorem toInt_lt (a : List UInt8) : toInt a < 256 ^ a.length := by
  induction a with
  | nil => decide
  | cons b a ih =>
    have := b.toNat_lt
    have e := toInt_append [b] a
    have o : toInt [b] = b.toNat := by simp [toInt]
    have m := Nat.mul_le_mul_right (256 ^ a.length) (Nat.le_of_lt_succ this)
    rw [List.singleton_append, o] at e
    rw [e, List.length_cons, Nat.pow_succ]
    omega

theorem toInt_take (l : List UInt8) (k : Nat) :
    toInt l / 256 ^ (l.length - k) = toInt (l.take k) := by
  have e := toInt_append (l.take k) (l.drop k)
  have b := toInt_lt (l.drop k)
  rw [List.take_append_drop] at e
  rw [List.length_drop] at e b
  rw [e, Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt b, Nat.add_zero]

theorem toInt_next {l : List UInt8} {k : Nat} (h : k < l.length) :
    toInt (l.take (k + 1)) = 256 * toInt (l.take k) + (l.getD k 0).toNat := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, toInt_append, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h]
  simp only [toInt, List.length_singleton, List.foldl_cons, List.foldl_nil, Option.getD_some]
  omega

/-! ## Digits -/

theorem nibble_eq {l : List UInt8} (h : l.length = 16) {i : Nat} (hi : i < 32) : Spec.SlhDsa.nibble l i =
    if i % 2 = 0 then (l.getD (i / 2) 0).toNat / 16 else (l.getD (i / 2) 0).toNat % 16 := by
  have t := toInt_take l (i / 2 + 1)
  have b := (l.getD (i / 2) 0).toNat_lt
  rw [toInt_next (by omega), h] at t
  unfold Spec.SlhDsa.nibble
  by_cases c : i % 2 = 0
  · rw [ite_eq_left c, show 31 - i = 2 * (16 - (i / 2 + 1)) + 1 by omega, Nat.pow_succ, Nat.pow_mul,
      ← Nat.div_div_eq_div_mul, show 16 ^ 2 = 256 from rfl, t]
    omega
  · rw [ite_eq_right c, show 31 - i = 2 * (16 - (i / 2 + 1)) by omega, Nat.pow_mul, show 16 ^ 2 = 256 from rfl, t]
    omega

theorem low_bits (x : UInt64) (k : Nat) {y : UInt64} (h : y.toNat = 2 ^ k - 1) : (x &&& y).toNat = x.toNat % 2 ^ k := by
  rw [UInt64.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

theorem nibble_shift : ∀ j < 32, (((UInt64.ofNat j &&& 15) ^^^ 1) * 4).toNat =
    8 * (j / 2 % 8) + if j % 2 = 0 then 4 else 0 := by decide

theorem of_toNat (x : UInt64) : UInt64.ofNat x.toNat = x := by simp

theorem node_getD (m : Mem w) (i : Nat) {k : Nat} (h : k < 16) : ((node m i).getD k 0).toNat =
    (m.read (if k < 8 then i else i + 1)).toNat / 256 ^ (k % 8) % 256 := by
  unfold node
  rw [Sha256.getD_append, little_length]
  by_cases c : k < 8
  · rw [ite_eq_left c, ite_eq_left c, little_getD _ c, Nat.mod_eq_of_lt c]
  · rw [ite_eq_right c, ite_eq_right c, little_getD _ (by omega), show k % 8 = k - 8 by omega]

theorem nibble_did (m : Mem w) {i : UInt64} (h : i.toNat < 32) :
    (nibble m i).toNat = Spec.SlhDsa.nibble (node m 21) i.toNat := by
  have s := nibble_shift i.toNat h
  rw [of_toNat] at s
  rw [nibble_eq (node_length m 21) h, node_getD m 21 (by omega)]
  have v : (if i < 16 then word m 21 else word m 22) = m.read (if i.toNat / 2 < 8 then 21 else 21 + 1) := by
    have : i < 16 ↔ i.toNat / 2 < 8 := by
      rw [UInt64.lt_iff_toNat_lt, show (16 : UInt64).toNat = 16 from rfl]; omega
    by_cases c : i.toNat / 2 < 8
    · rw [ite_eq_left (this.mpr c), ite_eq_left c, Mem.word_eq]; rfl
    · rw [ite_eq_right (mt this.mp c), ite_eq_right c, Mem.word_eq]; rfl
  unfold nibble
  simp only
  rw [v]
  generalize m.read _ = x
  rw [low_bits _ 4 rfl, shifted _ _ (by rw [s]; split <;> omega), s]
  by_cases c : i.toNat % 2 = 0
  · rw [ite_eq_left c, ite_eq_left c, Nat.pow_add, Nat.pow_mul, ← Nat.div_div_eq_div_mul]
    simp only [Nat.reducePow]
    omega
  · rw [ite_eq_right c, ite_eq_right c, Nat.add_zero, Nat.pow_mul]
    simp only [Nat.reducePow]
    omega

theorem nibble_lt (l : List UInt8) (i : Nat) : Spec.SlhDsa.nibble l i < 16 := Nat.mod_lt _ (by decide)

theorem left_le (l : List UInt8) (i : Nat) : Spec.SlhDsa.left l i ≤ 15 * i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => unfold Spec.SlhDsa.left; omega

theorem sum_did (m : Mem w) : (sum m).read 31 = .ofNat (Spec.SlhDsa.left (node m 21) 32) ∧
    (∀ j, j ≠ 31 → (sum m).read j = m.read j) ∧ (sum m).rounds = m.rounds + 32 := by
  unfold sum
  refine loop_rule (w := w)
    (P := fun left i m' => i.toNat + left = 32 ∧ m'.read 31 = .ofNat (Spec.SlhDsa.left (node m 21) i.toNat) ∧
      (∀ j, j ≠ 31 → m'.read j = m.read j) ∧ m'.rounds = m.rounds + i.toNat)
    (Q := fun m' => m'.read 31 = _ ∧ (∀ j, j ≠ 31 → m'.read j = m.read j) ∧ m'.rounds = _) ?_ ?_ ?_
  · intro left i m' ⟨a, b, c, d⟩
    have i1 := next i (by omega)
    have e : node m'.tick 21 = node m 21 := by
      unfold node; rw [Mem.read_tick, Mem.read_tick, c _ (by decide), c _ (by decide)]
    have k := nibble_did m'.tick (i := i) (by omega)
    rw [e] at k
    have lt := nibble_lt (node m 21) i.toNat
    refine ⟨by omega, ?_, fun j hj => ?_, by rw [Mem.rounds_put, Mem.rounds_tick, d, i1]; omega⟩
    · rw [Mem.read_put, ite_eq_left (by decide), Mem.word_eq, Mem.read_tick, i1, Spec.SlhDsa.left,
        ← Sha256.ofNat_add]
      show m'.read 31 + _ = _
      rw [b]
      congr 1
      rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
        (by rw [k]; exact Nat.le_of_lt_succ lt)), k, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rfl
    · rw [Mem.read_put, ite_eq_right (by simpa using hj)]; exact c j hj
  · intro i m' ⟨a, b, c, d⟩
    have : i.toNat = 32 := by omega
    rw [this] at b d
    exact ⟨b, c, d⟩
  · refine ⟨rfl, ?_, fun j hj => ?_, rfl⟩
    · rw [Mem.read_put]; rfl
    · rw [Mem.read_put, ite_eq_right (by simpa using hj)]

theorem digit_did (m : Mem w) {i : UInt64} (h : i.toNat < 35)
    (s : m.read 31 = .ofNat (Spec.SlhDsa.left (node m 21) 32)) :
    (digit m i).toNat = Spec.SlhDsa.digit (node m 21) i.toNat := by
  have lt : i < 32 ↔ i.toNat < 32 := UInt64.lt_iff_toNat_lt
  unfold digit Spec.SlhDsa.digit
  by_cases c : i.toNat < 32
  · rw [ite_eq_left (lt.mpr c), ite_eq_left c, nibble_did m c]
  · have l := left_le (node m 21) 32
    have e : ((34 - i) * 4).toNat = 4 * (34 - i.toNat) := by
      rw [UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      simp only [UInt64.toNat_ofNat]; omega
    rw [ite_eq_right (mt lt.mp c), ite_eq_right c, low_bits _ 4 rfl, shifted _ _ (by omega), e, Mem.word_eq]
    show (m.read 31).toNat / _ % _ = _
    rw [s, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := Spec.SlhDsa.left _ _) (by omega), Nat.pow_mul]

theorem digit_le (l : List UInt8) (i : Nat) : Spec.SlhDsa.digit l i ≤ 15 := by
  unfold Spec.SlhDsa.digit
  split
  · exact Nat.le_of_lt_succ (nibble_lt l i)
  · omega

/-! ## What the message chooses -/

/-- The 32 bytes in words 25 to 28. -/
noncomputable def chosen (m : Mem w) : List UInt8 := node m 25 ++ node m 27

theorem chosen_length (m : Mem w) : (chosen m).length = 32 := by simp [chosen, node_length]

theorem picked_shift : ∀ j < 32, ((UInt64.ofNat j &&& 7) * 8).toNat = 8 * (j % 8) := by decide

theorem picked_did (m : Mem w) {i : UInt64} (h : i.toNat < 32) :
    (picked m i).toNat = ((chosen m).getD i.toNat 0).toNat := by
  have s := picked_shift i.toNat h
  rw [of_toNat] at s
  have v : (if i < 8 then word m 25 else if i < 16 then word m 26 else if i < 24 then word m 27 else word m 28) =
      m.read (if i.toNat < 16 then if i.toNat < 8 then 25 else 25 + 1
        else if i.toNat - 16 < 8 then 27 else 27 + 1) := by
    simp only [UInt64.lt_iff_toNat_lt, Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    repeat' split
    all_goals first | rfl | omega
  unfold picked chosen
  simp only
  rw [v, low_bits _ 8 rfl, shifted _ _ (by omega), s, Nat.pow_mul, Sha256.getD_append, node_length]
  by_cases c : i.toNat < 16
  · rw [ite_eq_left c, ite_eq_left c, node_getD m 25 c]
  · rw [ite_eq_right c, ite_eq_right c, node_getD m 27 (by omega), show (i.toNat - 16) % 8 = i.toNat % 8 by omega]

theorem choice_shift : ∀ j < 14, 4096 ^ (13 - j) = 256 ^ (21 - (3 * j / 2 + 1 + 1)) * if j % 2 = 0 then 16 else 1 := by
  decide

theorem choice_did (m : Mem w) {i : UInt64} (h : i.toNat < 14) :
    (choice m i).toNat = Spec.SlhDsa.choice (chosen m) i.toNat := by
  have a : ((3 * i) >>> 1).toNat = 3 * i.toNat / 2 := by
    rw [shifted _ _ (by decide), UInt64.toNat_mul]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have a1 := next ((3 * i) >>> 1) (by omega)
  have p := picked_did m (i := (3 * i) >>> 1) (by omega)
  have p1 := picked_did m (i := (3 * i) >>> 1 + 1) (by omega)
  rw [a] at p a1
  rw [a1] at p1
  have len : ((chosen m).take 21).length = 21 := by rw [List.length_take, chosen_length]; rfl
  have t := toInt_take ((chosen m).take 21) (3 * i.toNat / 2 + 1 + 1)
  rw [toInt_next (k := 3 * i.toNat / 2 + 1) (by omega), toInt_next (k := 3 * i.toNat / 2) (by omega), len] at t
  have g : ∀ k < 21, ((chosen m).take 21).getD k 0 = (chosen m).getD k 0 := fun k hk => by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [g _ (by omega), g _ (by omega), ← p, ← p1] at t
  have b := ((chosen m).getD (3 * i.toNat / 2) 0).toNat_lt
  have b1 := ((chosen m).getD (3 * i.toNat / 2 + 1) 0).toNat_lt
  rw [← p] at b
  rw [← p1] at b1
  unfold choice Spec.SlhDsa.choice
  simp only
  generalize picked m ((3 * i) >>> 1) = x at *
  generalize picked m ((3 * i) >>> 1 + 1) = y at *
  have two : (x * 256 + y).toNat = x.toNat * 256 + y.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.toNat_ofNat]; omega
  have i4 : (4096 * i).toNat = 4096 * i.toNat := by
    rw [UInt64.toNat_mul]; simp only [UInt64.toNat_ofNat]; omega
  rw [choice_shift i.toNat h, ← Nat.div_div_eq_div_mul, t]
  generalize toInt _ = z
  by_cases c : i.toNat % 2 = 0
  · rw [ite_eq_left ((odd_iff i).mpr c), ite_eq_left c, UInt64.toNat_add, shifted _ _ (by decide), two, i4,
      show (4 : UInt64).toNat = 4 from rfl]
    omega
  · rw [ite_eq_right (mt (odd_iff i).mp c), ite_eq_right c, UInt64.toNat_add, low_bits _ 12 rfl, two, i4]
    omega

theorem taken {l : List UInt8} {a k : Nat} (h : a + k ≤ l.length) :
    (l.drop a).take k = (List.range k).map fun j => l.getD (a + j) 0 := by
  refine List.ext_getElem (by simp; omega) fun j h1 _ => ?_
  simp only [List.length_take, List.length_drop] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a + j < l.length by omega)]

theorem lowest_did (m : Mem w) : (lowest m).toNat = Spec.SlhDsa.lowest (chosen m) := by
  have p := fun (i : UInt64) h => picked_did m (i := i) h
  have lt := fun i => ((chosen m).getD i 0).toNat_lt
  unfold lowest Spec.SlhDsa.lowest
  rw [taken (by rw [chosen_length]; decide)]
  simp only [List.range, List.range.loop, List.map, toInt, List.foldl_cons, List.foldl_nil, UInt64.toNat_add,
    UInt64.toNat_shiftLeft, low_bits (picked m 21) 6 (y := 63) rfl, p 21 (by decide), p 22 (by decide), p 23 (by decide), p 24 (by decide),
    p 25 (by decide), p 26 (by decide), p 27 (by decide), UInt64.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow,
    Nat.reduceMod, Nat.reduceAdd]
  have l1 := lt 21; have l2 := lt 22; have l3 := lt 23; have l4 := lt 24
  have l5 := lt 25; have l6 := lt 26; have l7 := lt 27
  clear p lt
  omega

theorem lowest_lt (l : List UInt8) : Spec.SlhDsa.lowest l < 2 ^ 54 := Nat.mod_lt _ (by decide)

theorem tree_did (m : Mem w) {j : UInt64} (h : j.toNat < 7) :
    (lowest m >>> (9 * j)).toNat = Spec.SlhDsa.tree (chosen m) j.toNat := by
  have e : (9 * j).toNat = 9 * j.toNat := by
    rw [UInt64.toNat_mul]; simp only [UInt64.toNat_ofNat]; omega
  rw [shifted _ _ (by omega), e, lowest_did]; rfl

theorem leaf_did (m : Mem w) {j : UInt64} (h : j.toNat < 7) :
    (leaf m j).toNat = Spec.SlhDsa.leaf (chosen m) j.toNat := by
  unfold leaf
  have z : j = 0 ↔ j.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  by_cases c : j.toNat = 0
  · rw [ite_eq_left (z.mpr c), c, Spec.SlhDsa.leaf, taken (by rw [chosen_length]; decide)]
    have p : (picked m 28).toNat = ((chosen m).getD 28 0).toNat := picked_did m (by decide)
    have q : (picked m 29).toNat = ((chosen m).getD 29 0).toNat := picked_did m (by decide)
    have a := ((chosen m).getD 28 0).toNat_lt
    have b := ((chosen m).getD 29 0).toNat_lt
    simp only [List.range, List.range.loop, List.map, toInt, List.foldl_cons, List.foldl_nil, UInt64.toNat_add,
      UInt64.toNat_mul, low_bits (picked m 28) 1 (y := 1) rfl, p, q, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd]
    omega
  · have e : (j - 1).toNat = j.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; rfl
    rw [ite_eq_right (mt z.mp c), low_bits _ 9 rfl, tree_did m (by omega), e]
    obtain ⟨k, hk⟩ : ∃ k, j.toNat = k + 1 := ⟨j.toNat - 1, by omega⟩
    rw [hk]; rfl

/-! ## The words from 32 on -/

theorem look_eq (m : Mem w) (i : UInt64) : look m i = m.read i.toNat := by
  unfold look
  split
  · next h => exact Mem.get_eq m i _
  · next h =>
    have : m.words.size ≤ i.toNat := by
      rw [m.sized]; exact Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr h)
    simp [Mem.read, Array.getD, Nat.not_lt.mpr this]

theorem keep_read (m : Mem w) {i : UInt64} (v : UInt64) (h : i.toNat < w.toNat) (j : Nat) :
    (keep m i v).read j = if j = i.toNat then v else m.read j := by
  unfold keep
  rw [dite_eq_left (UInt64.lt_iff_toNat_lt.mpr h), Mem.read_set]

theorem keep_rounds (m : Mem w) (i v : UInt64) : (keep m i v).rounds = m.rounds := by
  unfold keep; split <;> rfl

theorem remember_did (m : Mem w) {i : UInt64} (hw : 128 ≤ w.toNat) (hi : i.toNat < 35) :
    node (remember m i) (32 + 2 * i.toNat) = node m 23 ∧
      (∀ j, j ≠ 32 + 2 * i.toNat → j ≠ 33 + 2 * i.toNat → (remember m i).read j = m.read j) ∧
        (remember m i).rounds = m.rounds := by
  have a : (32 + 2 * i).toNat = 32 + 2 * i.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.toNat_ofNat]; omega
  have b : (33 + 2 * i).toNat = 33 + 2 * i.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.toNat_ofNat]; omega
  have r : ∀ j, (remember m i).read j =
      if j = 33 + 2 * i.toNat then m.read 24 else if j = 32 + 2 * i.toNat then m.read 23 else m.read j := by
    intro j
    have g : (keep m (32 + 2 * i) (m.word 23)).read 24 = m.read 24 := by
      rw [keep_read _ _ (by omega), ite_eq_right (by omega)]
    unfold remember
    simp only
    rw [keep_read _ _ (by omega), b, Mem.word_eq _ 24]
    show (if _ then (keep m (32 + 2 * i) (m.word 23)).read 24 else _) = _
    rw [g, keep_read _ _ (by omega), a, Mem.word_eq]
    rfl
  refine ⟨?_, fun j x y => by rw [r, ite_eq_right y, ite_eq_right x], ?_⟩
  · unfold node
    rw [r, r, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
  · unfold remember
    simp only
    rw [keep_rounds, keep_rounds]

/-- What is left alone while the ends are remembered: the words from 17 up to a bound, but the two that are worked
on. -/
def Low (bound : Nat) (m m' : Mem w) : Prop := ∀ j, 17 ≤ j → j < bound → j ≠ 23 → j ≠ 24 → m'.read j = m.read j

theorem Low.trans {b : Nat} {x y z : Mem w} (h : Low b x y) (h' : Low b y z) : Low b x z :=
  fun j p q s u => (h' j p q s u).trans (h j p q s u)

theorem Kept.low {m' : Mem w} (k : Kept m m') (b : Nat) : Low b m m' := fun j p _ s u => k j p s u

theorem Low.ready {b : Nat} (hb : 21 ≤ b) {m' : Mem w} (k : Low b m m') (h : Ready seed m) : Ready seed m' :=
  ⟨h.1, fun i hi => by rw [k _ (by omega) (by omega) (by omega) (by omega), h.2 i hi]⟩

theorem Low.chosen {b : Nat} (hb : 29 ≤ b) {m' : Mem w} (k : Low b m m') : chosen m' = chosen m := by
  unfold SlhDsa.chosen node
  rw [k 25 (by omega) (by omega) (by omega) (by omega), k (25 + 1) (by omega) (by omega) (by omega) (by omega),
    k 27 (by omega) (by omega) (by omega) (by omega), k (27 + 1) (by omega) (by omega) (by omega) (by omega)]

theorem Kept.node {m' : Mem w} (k : Kept m m') {i : Nat} (hi : 24 < i) : node m' i = node m i := by
  unfold SlhDsa.node
  rw [k i (by omega) (by omega) (by omega), k (i + 1) (by omega) (by omega) (by omega)]

theorem Msg.tick (h : Msg l f r m) : Msg l f (r + 1) m.tick :=
  ⟨⟨⟨h.held.rest.hash, h.held.rest.block⟩, h.held.length⟩, h.same, by
    have := h.work
    rw [Mem.rounds_tick]; omega⟩

theorem flat_two (g : Nat → List UInt8) (c : Nat) : (List.range (2 * c)).flatMap g =
    (List.range c).flatMap fun i => g (2 * i) ++ g (2 * i + 1) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [show 2 * (c + 1) = 2 * c + 1 + 1 by omega, List.range_succ, List.range_succ, List.range_succ (n := c)]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, ih]

theorem flat_length {g : Nat → List UInt8} {k : Nat} (h : ∀ i, (g i).length = k) (c : Nat) :
    ((List.range c).flatMap g).length = c * k := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h]
    rw [Nat.succ_mul]

theorem flat_congr {g g' : Nat → List UInt8} {c : Nat} (h : ∀ i < c, g i = g' i) :
    (List.range c).flatMap g = (List.range c).flatMap g' := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, ih fun i hi => h i (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, h c (by omega)]

theorem gather_did (h : Ready seed m) {count : UInt64} (layer tree kind pair : UInt64) {c : Nat}
    (hc : count.toNat = 2 * c) (small : c ≤ 35) {e : Nat → List UInt8} (he : ∀ i < c, node m (32 + 2 * i) = e i) :
    node (gather m count layer tree kind pair) 23 =
      short seed ⟨layer.toNat, tree.toNat, kind.toNat, pair.toNat, 0, 0⟩ ((List.range c).flatMap e) ∧
    Kept m (gather m count layer tree kind pair) ∧
      (gather m count layer tree kind pair).rounds = m.rounds + 2 * c + 32 * ((16 * c + 94) / 64) := by
  have s := start_msg h layer tree kind pair 0 0
  unfold gather
  simp only
  generalize start m layer tree kind pair 0 0 = m₁ at s ⊢
  let g := fun j => little (m.read (32 + j))
  have L : Msg (seed ++ List.replicate 48 0 ++
      (Address.mk layer.toNat tree.toNat kind.toNat pair.toNat 0 0).bytes ++ (List.range count.toNat).flatMap g)
      m.read (m.rounds + count.toNat) (loop count 0 m₁ fun i m => .again (i + 1) (feed m (look m (32 + i)))) := by
    refine loop_rule (w := w)
      (P := fun left i m' => i.toNat + left = count.toNat ∧ Msg (seed ++ List.replicate 48 0 ++
        (Address.mk layer.toNat tree.toNat kind.toNat pair.toNat 0 0).bytes ++ (List.range i.toNat).flatMap g)
        m.read (m.rounds + i.toNat) m')
      (Q := fun m' => Msg _ _ _ m') ?_ ?_ ?_
    · intro left i m' ⟨a, b⟩
      have i1 := next i (by omega)
      have p : (32 + i).toNat = 32 + i.toNat := by
        rw [UInt64.toNat_add]; simp only [UInt64.toNat_ofNat]; omega
      have d := feed_did b.tick (look m'.tick (32 + i))
      rw [look_eq, p, b.tick.same _ (by omega)] at d
      refine ⟨by omega, ?_⟩
      rw [look_eq, p, b.tick.same _ (by omega), i1, List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← List.append_assoc]
      exact d
    · intro i m' ⟨a, b⟩
      rw [show count.toNat = i.toNat by omega]; exact b
    · refine ⟨Nat.zero_add _, ?_⟩
      show Msg (_ ++ []) _ _ _
      rw [List.append_nil]
      exact s
  rw [hc, flat_two, flat_congr (g' := e) fun i hi => by rw [← he i hi]; rfl] at L
  have len : ((List.range c).flatMap e).length = 16 * c := by
    rw [← flat_congr he, flat_length (fun i => node_length m _), Nat.mul_comm]
  have d := hashed h.1 L
  rw [len] at d
  exact d

/-! ## The trees that sign the message, and the layers -/

theorem forest_did (h : Ready seed m) (hw : 128 ≤ w.toNat) (t : Input n) :
    node (forest t m) 23 = Spec.SlhDsa.forest seed (chosen m) (signature t) ∧ Low 32 m (forest t m) ∧
      (forest t m).rounds = m.rounds + 6162 := by
  have tr := lowest_did m
  have pr := leaf_did m (j := 0) (by decide)
  unfold forest
  simp only
  generalize lowest m = tree at tr ⊢
  generalize leaf m 0 = pair at pr ⊢
  have L : ∀ m₂ : Mem w, (loop 14 0 m fun i m =>
        .again (i + 1) (remember (climb t (once (take t m (1 + 13 * i)) 0 tree 3 pair 0 (choice m i)) 12 (2 + 13 * i) 0
          tree 3 pair (choice m i)) i)) = m₂ →
      Low 32 m m₂ ∧ (∀ k < 14, node m₂ (32 + 2 * k) = Spec.SlhDsa.rootOf seed (chosen m) (signature t) k) ∧
        m₂.rounds = m.rounds + 429 * 14 := by
    intro m₂ hm₂
    rw [← hm₂]
    refine loop_rule (w := w)
      (P := fun left i m' => i.toNat + left = 14 ∧ Low 32 m m' ∧
        (∀ k < i.toNat, node m' (32 + 2 * k) = Spec.SlhDsa.rootOf seed (chosen m) (signature t) k) ∧
          m'.rounds = m.rounds + 429 * i.toNat)
      (Q := fun m' => Low 32 m m' ∧ (∀ k < 14, node m' (32 + 2 * k) = Spec.SlhDsa.rootOf seed (chosen m) (signature t) k) ∧
        m'.rounds = m.rounds + 429 * 14) ?_ ?_ ?_
    · intro left i m' ⟨a, b, c, d⟩
      have i1 := next i (by omega)
      have b' : Low 32 m m'.tick := b
      have p1 : (1 + 13 * i).toNat = 1 + 13 * i.toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.toNat_ofNat]; omega
      have p2 : (2 + 13 * i).toNat = 2 + 13 * i.toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.toNat_ofNat]; omega
      have ch := choice_did m'.tick (i := i) (by omega)
      rw [b'.chosen (by decide)] at ch
      simp only
      generalize choice m'.tick i = index at ch ⊢
      have x := take_did t m'.tick (1 + 13 * i) (by omega)
      generalize take t m'.tick (1 + 13 * i) = a1 at x ⊢
      have r1 : Ready seed a1 := x.2.1.ready (b'.ready (by decide) h)
      have y := once_did r1 0 tree 3 pair 0 index
      generalize once a1 0 tree 3 pair 0 index = a2 at y ⊢
      have z := climb_did (y.2.1.ready r1) t 12 (2 + 13 * i) 0 tree 3 pair index (by decide)
        (by rw [p2]; show _ + 12 ≤ _; omega) (b := 0) (c := index.toNat)
      generalize climb t a2 12 (2 + 13 * i) 0 tree 3 pair index = a3 at z ⊢
      have u := remember_did a3 (i := i) hw (by omega)
      generalize remember a3 i = a4 at u ⊢
      have k3 : Kept m'.tick a3 := (x.2.1.trans y.2.1).trans z.2.1
      refine ⟨by omega, b'.trans fun j p q s v => ?_, fun k hk => ?_, ?_⟩
      · rw [u.2.1 j (by omega) (by omega)]; exact k3 j p s v
      · by_cases e : k = i.toNat
        · rw [e, u.1, z.1, y.1, x.1, p1, p2, ch, tr, pr]
          unfold Spec.SlhDsa.rootOf
          simp only [show 1 + 13 * i.toNat + 1 = 2 + 13 * i.toNat by omega]
          rfl
        · have hk' : k < i.toNat := by omega
          rw [← c k hk']
          show _ = node m'.tick _
          rw [← k3.node (by omega)]
          unfold node
          rw [u.2.1 _ (by omega) (by omega), u.2.1 _ (by omega) (by omega)]
      · rw [u.2.2, z.2.2, y.2.2, x.2.2, Mem.rounds_tick, d, i1]
        show _ + 33 * 12 = _
        omega
    · intro i m' ⟨a, b, c, d⟩
      rw [show i.toNat = 14 by omega] at c d
      exact ⟨b, c, d⟩
    · exact ⟨rfl, fun _ _ _ _ _ => rfl, fun k hk => absurd hk (Nat.not_lt_zero _), rfl⟩
  generalize hm₂ : (loop 14 0 m _) = m₂
  have L := L m₂ hm₂
  clear hm₂
  have g := gather_did (L.1.ready (by decide) h) (count := 28) 0 tree 4 pair (c := 14) rfl (by decide) L.2.1
  generalize gather m₂ 28 0 tree 4 pair = m₃ at g ⊢
  refine ⟨?_, L.1.trans (g.2.1.low 32), ?_⟩
  · rw [g.1, tr, pr]; rfl
  · rw [g.2.2, L.2.2]

theorem layerRoot_did (h : Ready seed m) (hw : 128 ≤ w.toNat) (t : Input n) {j : UInt64} (hj : j.toNat < 7) :
    node (layerRoot t m j) 23 = Spec.SlhDsa.layerRoot seed (chosen m) (signature t) j.toNat (node m 21) ∧
      Low 31 m (layerRoot t m j) ∧ (layerRoot t m j).rounds ≤ m.rounds + 18079 := by
  have tr := tree_did m hj
  have pr := leaf_did m hj
  have p0 : (183 + 44 * j).toNat = 183 + 44 * j.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.toNat_ofNat]; omega
  have p5 : (183 + 44 * j + 35).toNat = 183 + 44 * j.toNat + 35 := by
    rw [UInt64.toNat_add, p0]; simp only [UInt64.toNat_ofNat]; omega
  unfold layerRoot
  simp only
  generalize lowest m >>> (9 * j) = tree at tr ⊢
  generalize leaf m j = pair at pr ⊢
  generalize 183 + 44 * j = first at p0 p5 ⊢
  have s := sum_did m
  generalize sum m = m₁ at s ⊢
  have low : Low 31 m m₁ := fun k _ q _ _ => s.2.1 k (by omega)
  have n21 : node m₁ 21 = node m 21 := by unfold node; rw [s.2.1 _ (by decide), s.2.1 _ (by decide)]
  have s31 := s.1
  let e := fun i => Spec.SlhDsa.chain seed ⟨j.toNat, Spec.SlhDsa.tree (chosen m) j.toNat, 0,
    Spec.SlhDsa.leaf (chosen m) j.toNat, i, 0⟩ (Spec.SlhDsa.digit (node m 21) i)
      (part (signature t) (183 + 44 * j.toNat + i)) (15 - Spec.SlhDsa.digit (node m 21) i)
  have L : ∀ m₂ : Mem w, (loop 35 0 m₁ fun i m =>
        .again (i + 1) (remember (chain (take t m (first + i)) j tree pair i (digit m i)) i)) = m₂ →
      Low 32 m₁ m₂ ∧ (∀ k < 35, node m₂ (32 + 2 * k) = e k) ∧ m₂.rounds ≤ m₁.rounds + 496 * 35 := by
    intro m₂ hm₂
    rw [← hm₂]
    refine loop_rule (w := w)
      (P := fun left i m' => i.toNat + left = 35 ∧ Low 32 m₁ m' ∧
        (∀ k < i.toNat, node m' (32 + 2 * k) = e k) ∧ m'.rounds ≤ m₁.rounds + 496 * i.toNat)
      (Q := fun m' => Low 32 m₁ m' ∧ (∀ k < 35, node m' (32 + 2 * k) = e k) ∧ m'.rounds ≤ m₁.rounds + 496 * 35) ?_ ?_ ?_
    · intro left i m' ⟨a, b, c, d⟩
      have i1 := next i (by omega)
      have b' : Low 32 m₁ m'.tick := b
      have p1 : (first + i).toNat = 183 + 44 * j.toNat + i.toNat := by
        rw [UInt64.toNat_add]; omega
      have n21' : node m'.tick 21 = node m 21 := by
        rw [← n21]; unfold node
        rw [b' _ (by decide) (by decide) (by decide) (by decide), b' _ (by decide) (by decide) (by decide) (by decide)]
      have dg := digit_did m'.tick (i := i) (by omega)
        (by rw [n21', b' _ (by decide) (by decide) (by decide) (by decide), s31])
      rw [n21'] at dg
      have le := digit_le (node m 21) i.toNat
      simp only
      generalize digit m'.tick i = number at dg ⊢
      have x := take_did t m'.tick (first + i) (by omega)
      generalize take t m'.tick (first + i) = a1 at x ⊢
      have r1 : Ready seed a1 := x.2.1.ready (b'.ready (by decide) (low.ready (by decide) h))
      have z := chain_did r1 j tree pair i (first := number) (by omega)
      generalize chain a1 j tree pair i number = a3 at z ⊢
      have u := remember_did a3 (i := i) hw (by omega)
      generalize remember a3 i = a4 at u ⊢
      have k3 : Kept m'.tick a3 := x.2.1.trans z.2.1
      refine ⟨by omega, b'.trans fun k p q s v => ?_, fun k hk => ?_, ?_⟩
      · rw [u.2.1 k (by omega) (by omega)]; exact k3 k p s v
      · by_cases c' : k = i.toNat
        · rw [c', u.1, z.1, x.1, p1, dg, tr, pr]
        · have hk' : k < i.toNat := by omega
          rw [← c k hk']
          show _ = node m'.tick _
          rw [← k3.node (by omega)]
          unfold node
          rw [u.2.1 _ (by omega) (by omega), u.2.1 _ (by omega) (by omega)]
      · rw [u.2.2, z.2.2, x.2.2, Mem.rounds_tick, i1]
        omega
    · intro i m' ⟨a, b, c, d⟩
      rw [show i.toNat = 35 by omega] at c d
      exact ⟨b, c, d⟩
    · exact ⟨rfl, fun _ _ _ _ _ => rfl, fun k hk => absurd hk (Nat.not_lt_zero _), Nat.le_refl _⟩
  generalize hm₂ : (loop 35 0 m₁ _) = m₂
  have L := L m₂ hm₂
  clear hm₂
  have low₂ : Low 31 m m₂ := low.trans fun k p q s u => L.1 k p (by omega) s u
  have g := gather_did (low₂.ready (by decide) h) (count := 70) j tree 1 pair (c := 35) rfl (by decide) L.2.1
  generalize gather m₂ 70 j tree 1 pair = m₃ at g ⊢
  have low₃ := low₂.trans (g.2.1.low 31)
  have z := climb_did (low₃.ready (by decide) h) t 9 (first + 35) j tree 2 0 pair (by decide)
    (by rw [p5]; show _ + 9 ≤ _; omega) (b := 0) (c := 0)
  generalize climb t m₃ 9 (first + 35) j tree 2 0 pair = m₄ at z ⊢
  refine ⟨?_, low₃.trans (z.2.1.low 31), ?_⟩
  · rw [z.1, g.1, tr, pr, p5]; rfl
  · have a := z.2.2
    have b := g.2.2
    have c := L.2.2
    have d := s.2.2
    have : (9 : UInt64).toNat = 9 := rfl
    omega

/-! ## The whole -/

theorem started (m : Mem w) : Msg [] m.read (m.rounds + 32) (startCall w m) := by
  have s := start_did m
  exact ⟨s.1, s.2.1, by rw [s.2.2]; rfl⟩

theorem Msg.word (h : Msg l f r m) (i : UInt64) {small : i.toNat < 32} (above : 17 ≤ i.toNat) :
    word m i small = f i.toNat := (Mem.word_eq m i small).trans (h.same _ above)

theorem prepare_did (m : Mem w) : Ready (node m 0) (prepare m) ∧ node (prepare m) 21 = node m 0 ∧
    node (prepare m) 29 = node m 2 ∧ (prepare m).rounds = m.rounds + 38 := by
  unfold prepare
  simp only
  generalize hm : (put _ 30 _ : Mem w) = m₁
  have r : m₁.read 21 = m.read 0 ∧ m₁.read 22 = m.read 1 ∧ m₁.read 29 = m.read 2 ∧ m₁.read 30 = m.read 3 ∧
      m₁.rounds = m.rounds := by
    rw [← hm]; simp [Mem.word_eq]
  clear hm
  have s := started m₁
  generalize startCall w m₁ = m₂ at s ⊢
  have a := feed_did s (word m₂ 21)
  rw [show word m₂ 21 = m₁.read 21 from s.word 21 (by decide)] at a ⊢
  generalize feed m₂ (m₁.read 21) = m₃ at a ⊢
  have b := feed_did a (word m₃ 22)
  rw [show word m₃ 22 = m₁.read 22 from a.word 22 (by decide)] at b ⊢
  generalize feed m₃ (m₁.read 22) = m₄ at b ⊢
  rw [r.1, r.2.1, r.2.2.2.2] at b
  have b : Msg (node m 0) m₁.read (m.rounds + 32) m₄ := b
  have L : Msg (node m 0 ++ List.replicate 48 0) m₁.read (m.rounds + 32 + 6)
      (loop 6 0 m₄ fun i m => .again (i + 1) (feed m 0)) := by
    refine loop_rule (w := w)
      (P := fun left i m' => i.toNat + left = 6 ∧
        Msg (node m 0 ++ List.replicate (8 * i.toNat) 0) m₁.read (m.rounds + 32 + i.toNat) m')
      (Q := fun m' => Msg _ _ _ m') ?_ ?_ ?_
    · intro left i m' ⟨x, y⟩
      have i1 := next i (by omega)
      have d := feed_did y.tick 0
      refine ⟨by omega, ?_⟩
      rw [i1, Nat.mul_succ, ← List.replicate_append_replicate, ← List.append_assoc]
      exact d
    · intro i m' ⟨x, y⟩
      rw [show i.toNat = 6 by omega] at y; exact y
    · refine ⟨rfl, ?_⟩
      show Msg (_ ++ []) _ _ _
      rw [List.append_nil]; exact b
  generalize (loop 6 0 m₄ _) = m₅ at L ⊢
  have len : (node m 0 ++ List.replicate 48 (0 : UInt8)).length = 64 := by simp [node_length]
  have ha := L.held.rest.hash
  have work := L.work
  rw [len] at ha work
  have h0 := ha 0 (by decide); have h1 := ha 1 (by decide); have h2 := ha 2 (by decide); have h3 := ha 3 (by decide)
  have s21 := L.same 21 (by decide); have s22 := L.same 22 (by decide)
  have s29 := L.same 29 (by decide); have s30 := L.same 30 (by decide)
  refine ⟨⟨node_length m 0, fun i hi => ?_⟩, ?_, ?_, ?_⟩
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with e | e | e | e <;> subst e <;> simp [Mem.word_eq, h0, h1, h2, h3]
  · simp [node, s21, s22, r.1, r.2.1]
  · simp [node, s29, s30, r.2.2.1, r.2.2.2.1]
  · simp only [Mem.rounds_put]; omega

theorem opening_did (t : Input n) (m : Mem w) :
    Msg (part (signature t) 0 ++ node m 21) m.read (m.rounds + 32) (opening t m) := by
  have s := started m
  unfold opening
  simp only
  generalize startCall w m = m₁ at s ⊢
  have a := feed_did (feed_did s (long t 0)) (long t 8)
  generalize feed (feed m₁ (long t 0)) (long t 8) = m₂ at a ⊢
  have p : little (long t 0) ++ little (long t 8) = part (signature t) 0 := part_did t 0 (by decide)
  rw [List.nil_append, p] at a
  have b := feed_did a (word m₂ 21)
  rw [show word m₂ 21 = m.read 21 from a.word 21 (by decide)] at b ⊢
  generalize feed m₂ (m.read 21) = m₃ at b ⊢
  have c := feed_did b (word m₃ 22)
  rw [show word m₃ 22 = m.read 22 from b.word 22 (by decide)] at c ⊢
  rw [List.append_assoc] at c
  exact c

theorem closeAll_did (h : Msg l f r m) : chosen (closeAll m) = (digest l).bytes ∧
    (∀ j, 17 ≤ j → j < 25 ∨ 28 < j → (closeAll m).read j = f j) ∧
      (closeAll m).rounds + 32 = r + 32 * ((l.length + 72) / 64) := by
  have d := finish_did h.held
  unfold closeAll
  generalize finish m = m₁ at d ⊢
  simp only
  refine ⟨?_, fun j a b => ?_, ?_⟩
  · have e := word_bytes (digest l)
    rw [← List.take_append_drop 16 (digest l).bytes, ← e.1, ← e.2, ← d.1 0 (by decide), ← d.1 1 (by decide),
      ← d.1 2 (by decide), ← d.1 3 (by decide)]
    simp [chosen, node]
  · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    iterate 4 rw [ite_eq_right (by omega)]
    rw [d.2.1 j a, h.same j a]
  · have := h.work
    simp only [Mem.rounds_put]
    rw [d.2.2]
    split <;> omega

/-- What a step on the whole leaves alone: the hash value to start from, and the root that the key has. -/
def Holds (m m' : Mem w) : Prop := ∀ j, 17 ≤ j → j < 21 ∨ j = 29 ∨ j = 30 → m'.read j = m.read j

theorem Holds.trans {a b c : Mem w} (h : Holds a b) (h' : Holds b c) : Holds a c :=
  fun j x y => (h' j x y).trans (h j x y)

theorem Holds.ready {m' : Mem w} (k : Holds m m') (h : Ready seed m) : Ready seed m' :=
  ⟨h.1, fun i hi => by rw [k _ (by omega) (by omega), h.2 i hi]⟩

theorem Holds.root {m' : Mem w} (k : Holds m m') : node m' 29 = node m 29 := by
  unfold node; rw [k _ (by decide) (by decide), k _ (by decide) (by decide)]

/-- The message is what comes after the signature. -/
noncomputable def message (t : Input n) : List UInt8 := t.view.slice 7856 (n.toNat - 7856)

theorem slice_next (v : Bytes) (a k : Nat) : v.slice a (k + 1) = v.slice a k ++ [v.byte (a + k)] := by
  simp [Bytes.slice, List.range_succ]

theorem choose_did (t : Input n) (m : Mem w) (hn : 7856 ≤ n.toNat) :
    chosen (choose t m) =
      Spec.SlhDsa.chosen (part (signature t) 0) (node m 21 ++ node m 29) (message t) ∧
    Holds m (choose t m) ∧ (choose t m).rounds =
      m.rounds + (n.toNat - 7856) + 32 * ((n.toNat - 7856 + 120) / 64) + 64 := by
  have plen : (part (signature t) 0).length = 16 := by simp [part, signature, Bytes.slice]
  unfold choose
  simp only
  have o := opening_did t m
  generalize opening t m = m₁ at o ⊢
  have a := feed_did o (word m₁ 29)
  rw [show word m₁ 29 = m.read 29 from o.word 29 (by decide)] at a ⊢
  generalize feed m₁ (m.read 29) = m₂ at a ⊢
  have b := feed_did a (word m₂ 30)
  rw [show word m₂ 30 = m.read 30 from a.word 30 (by decide)] at b ⊢
  generalize feed m₂ (m.read 30) = m₃ at b ⊢
  have most : (n - 7856).toNat = n.toNat - 7856 := by
    rw [UInt64.toNat_sub_of_le n 7856 (UInt64.le_iff_toNat_le.mpr hn)]; rfl
  have L : Msg (part (signature t) 0 ++ (node m 21 ++ node m 29) ++ message t) m.read
      (m.rounds + 32 + (n.toNat - 7856))
      (loop (n - 7856) 7856 m₃ fun i m => .again (i + 1) (byte m (t.at i))) := by
    refine loop_rule (w := w)
      (P := fun left i m' => i.toNat + left = n.toNat ∧ 7856 ≤ i.toNat ∧
        Msg (part (signature t) 0 ++ (node m 21 ++ node m 29) ++ t.view.slice 7856 (i.toNat - 7856)) m.read
          (m.rounds + 32 + (i.toNat - 7856)) m')
      (Q := fun m' => Msg (part (signature t) 0 ++ (node m 21 ++ node m 29) ++ message t) m.read
        (m.rounds + 32 + (n.toNat - 7856)) m') ?_ ?_ ?_
    · intro left i m' ⟨x, x', y⟩
      have lt := n.toNat_lt
      have i1 : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add]; simp only [UInt64.toNat_ofNat]; omega
      have d := byte_did y.tick (b := t.at i) (y := t.view.byte i.toNat) (Core.at_eq t i)
      refine ⟨by omega, by omega, ?_⟩
      rw [i1, show i.toNat + 1 - 7856 = (i.toNat - 7856) + 1 by omega, slice_next, ← List.append_assoc,
        show 7856 + (i.toNat - 7856) = i.toNat by omega]
      rw [Nat.add_assoc (m.rounds + 32)] at d
      exact d
    · intro i m' ⟨x, x', y⟩
      rw [show i.toNat = n.toNat by omega] at y; exact y
    · rw [most]
      refine ⟨by show 7856 + _ = _; omega, Nat.le_refl _, ?_⟩
      show Msg (_ ++ []) _ _ _
      rw [List.append_nil]
      simp only [node, List.append_assoc] at b ⊢
      exact b
  generalize (loop (n - 7856) 7856 m₃ _) = m₄ at L ⊢
  have c := closeAll_did L
  have len : (part (signature t) 0 ++ (node m 21 ++ node m 29) ++ message t).length = 48 + (n.toNat - 7856) := by
    simp only [List.length_append, plen, node_length, message, slice_length]
  rw [len] at c
  generalize hi : digest (part (signature t) 0 ++ (node m 21 ++ node m 29) ++ message t) = inner at c
  generalize closeAll m₄ = m₅ at c ⊢
  have o := opening_did t m₅
  have n21 : node m₅ 21 = node m 21 := by
    unfold node; rw [c.2.1 21 (by decide) (by decide), c.2.1 22 (by decide) (by decide)]
  rw [n21] at o
  generalize opening t m₅ = m₆ at o ⊢
  have a := feed_did o (word m₆ 25)
  rw [show word m₆ 25 = m₅.read 25 from o.word 25 (by decide)] at a ⊢
  generalize feed m₆ (m₅.read 25) = m₇ at a ⊢
  have b := feed_did a (word m₇ 26)
  rw [show word m₇ 26 = m₅.read 26 from a.word 26 (by decide)] at b ⊢
  generalize feed m₇ (m₅.read 26) = m₈ at b ⊢
  have a := feed_did b (word m₈ 27)
  rw [show word m₈ 27 = m₅.read 27 from b.word 27 (by decide)] at a ⊢
  generalize feed m₈ (m₅.read 27) = m₉ at a ⊢
  have b := feed_did a (word m₉ 28)
  rw [show word m₉ 28 = m₅.read 28 from a.word 28 (by decide)] at b ⊢
  generalize feed m₉ (m₅.read 28) = m₁₀ at b ⊢
  have b := four_did b 0
  have e : part (signature t) 0 ++ node m 21 ++ little (m₅.read 25) ++ little (m₅.read 26) ++ little (m₅.read 27) ++
      little (m₅.read 28) ++ number (UInt64.toNat 0) 4 =
      part (signature t) 0 ++ node m 21 ++ inner.bytes ++ List.replicate 4 0 := by
    rw [← c.1, show number (UInt64.toNat 0) 4 = List.replicate 4 0 by decide]
    simp only [chosen, node, List.append_assoc]
  rw [e] at b
  have d := closeAll_did b
  have il : inner.bytes.length = 32 := by rw [← c.1, chosen_length]
  refine ⟨?_, fun j x y => ?_, ?_⟩
  · rw [d.1]
    unfold Spec.SlhDsa.chosen
    rw [List.take_left' (node_length m 21), ← hi]
  · rw [d.2.1 j x (by omega), c.2.1 j x (by omega)]
  · have p := d.2.2
    have q := c.2.2
    simp only [List.length_append, plen, node_length, il, List.length_replicate] at p
    omega

theorem pass_did (m : Mem w) : node (pass m) 21 = node m 23 ∧
    (∀ j, j ≠ 21 → j ≠ 22 → (pass m).read j = m.read j) ∧ (pass m).rounds = m.rounds := by
  refine ⟨by simp [node, pass], fun j a b => by simp [pass, a, b], rfl⟩

theorem climbAll_did (h : Ready seed m) (hw : 128 ≤ w.toNat) (t : Input n) :
    node (climbAll t m) 21 = Spec.SlhDsa.top seed (chosen m) (signature t) 7 ∧ Holds m (climbAll t m) ∧
      (climbAll t m).rounds ≤ m.rounds + 132722 := by
  have g := forest_did h hw t
  unfold climbAll
  generalize forest t m = m₁ at g ⊢
  have p := pass_did m₁
  generalize pass m₁ = m₂ at p ⊢
  have k₂ : ∀ j, 17 ≤ j → j < 31 → j ≠ 21 → j ≠ 22 → j ≠ 23 → j ≠ 24 → m₂.read j = m.read j :=
    fun j a b c d e f => by rw [p.2.1 j c d, g.2.1 j a (by omega) e f]
  refine loop_rule (w := w)
    (P := fun left j m' => j.toNat + left = 7 ∧
      node m' 21 = Spec.SlhDsa.top seed (chosen m) (signature t) j.toNat ∧
      (∀ j, 17 ≤ j → j < 31 → j ≠ 21 → j ≠ 22 → j ≠ 23 → j ≠ 24 → m'.read j = m.read j) ∧
        m'.rounds ≤ m.rounds + 6162 + 18080 * j.toNat)
    (Q := fun m' => node m' 21 = Spec.SlhDsa.top seed (chosen m) (signature t) 7 ∧ Holds m m' ∧
      m'.rounds ≤ m.rounds + 132722) ?_ ?_ ?_
  · intro left j m' ⟨a, b, c, d⟩
    have j1 := next j (by omega)
    have r : Ready seed m'.tick := ⟨h.1, fun i hi => (c (17 + i) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans (h.2 i hi)⟩
    have ch : chosen m'.tick = chosen m := by
      unfold chosen node
      rw [show m'.tick.read = m'.read from rfl, c 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        c (25 + 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        c 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        c (27 + 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have l := layerRoot_did r hw t (j := j) (by omega)
    have n21 : node m'.tick 21 = node m' 21 := rfl
    rw [ch, n21, b] at l
    have w' : m'.tick.rounds = m'.rounds + 1 := Mem.rounds_tick m'
    generalize layerRoot t m'.tick j = m₃ at l ⊢
    have q := pass_did m₃
    refine ⟨by omega, ?_, fun i a' b' c' d' e' f' => ?_, ?_⟩
    · rw [q.1, l.1, j1, Spec.SlhDsa.top]
    · rw [q.2.1 i c' d', l.2.1 i a' b' e' f']; exact c i a' b' c' d' e' f'
    · have a := l.2.2
      have b := q.2.2
      omega
  · intro j m' ⟨a, b, c, d⟩
    have work : m'.rounds ≤ m.rounds + 132722 := by omega
    rw [show j.toNat = 7 by omega] at b
    exact ⟨b, fun j x y => c j x (by omega) (by omega) (by omega) (by omega) (by omega), work⟩
  · exact ⟨rfl, by rw [p.1, g.1, UInt64.toNat_zero, Spec.SlhDsa.top], k₂, by
      have a := p.2.2
      have b := g.2.2
      omega⟩

/-- What a call that answers yes or no in word 0 has done. -/
structure Says (m : Mem w) (yes : Bool) (most : Nat) : Prop where
  /-- The answer. -/
  answer : (m.read 0 == 1) = yes
  /-- The rounds. -/
  work : m.rounds ≤ most

/-- The most rounds for `n` bytes, of which 7,856 are the signature. -/
def most (n : Nat) : Nat := 132824 + (n - 7856) + 32 * ((n - 7856 + 120) / 64)

theorem Says.no (m : Mem w) {k : Nat} (h : m.rounds ≤ k) : Says (put m 0 0) false k :=
  ⟨by rw [Mem.read_put, ite_eq_left (by decide)]; decide, h⟩

theorem Says.yes (m : Mem w) {k : Nat} (h : m.rounds ≤ k) : Says (put m 0 1) true k :=
  ⟨by rw [Mem.read_put, ite_eq_left (by decide)]; decide, h⟩

theorem same_nodes (m : Mem w) :
    word m 21 = word m 29 ∧ word m 22 = word m 30 ↔ node m 21 = node m 29 := by
  rw [Mem.word_eq, Mem.word_eq, Mem.word_eq, Mem.word_eq]
  constructor
  · intro ⟨a, b⟩
    show little (m.read 21) ++ little (m.read 22) = little (m.read 29) ++ little (m.read 30)
    rw [show m.read 21 = m.read 29 from a, show m.read 22 = m.read 30 from b]
  · intro h
    have e := List.append_inj h (by rw [little_length, little_length])
    exact ⟨little_inj e.1, little_inj e.2⟩

theorem verify_did (t : Input n) (m : Mem w) :
    Says (verify t m) (decide (128 ≤ w.toNat ∧ 7856 ≤ n.toNat) &&
      Spec.SlhDsa.verify (node m 0 ++ node m 2) (signature t) (message t)) (m.rounds + most n.toNat) := by
  unfold verify
  by_cases c : 7856 ≤ n ∧ 128 ≤ w
  · have hn : 7856 ≤ n.toNat := UInt64.le_iff_toNat_le.mp c.1
    have hw : 128 ≤ w.toNat := UInt64.le_iff_toNat_le.mp c.2
    rw [ite_eq_left c, decide_eq_true ⟨hw, hn⟩, Bool.true_and]
    have p := prepare_did m
    generalize prepare m = m₁ at p ⊢
    have q := choose_did t m₁ hn
    generalize choose t m₁ = m₂ at q ⊢
    have z := climbAll_did (q.2.1.ready p.1) hw t
    generalize climbAll t m₂ = m₃ at z ⊢
    have root : node m₃ 29 = node m 2 := by rw [z.2.1.root, q.2.1.root, p.2.2.1]
    have work : m₃.rounds ≤ m.rounds + most n.toNat := by
      have a := z.2.2; have b := q.2.2; have c := p.2.2.2
      unfold most
      omega
    have sl : (signature t).length = 7856 := slice_length _ _ _
    have e : Spec.SlhDsa.verify (node m 0 ++ node m 2) (signature t) (message t) =
        decide (node m₃ 21 = node m₃ 29) := by
      unfold Spec.SlhDsa.verify
      rw [z.1, q.1, p.2.1, p.2.2.1, root, List.take_left' (node_length m 0), List.drop_left' (node_length m 0)]
      simp only [sl, true_and]
    rw [e]
    have s := same_nodes m₃
    simp only
    by_cases y : node m₃ 21 = node m₃ 29
    · rw [ite_eq_left (s.mpr y), decide_eq_true y]; exact Says.yes _ work
    · rw [ite_eq_right (mt s.mp y), decide_eq_false y]; exact Says.no _ work
  · have c' : ¬(128 ≤ w.toNat ∧ 7856 ≤ n.toNat) := fun h =>
      c ⟨UInt64.le_iff_toNat_le.mpr h.2, UInt64.le_iff_toNat_le.mpr h.1⟩
    rw [ite_eq_right c, decide_eq_false c', Bool.false_and]
    exact Says.no _ (Nat.le_add_right _ _)

/-! ## The linked call -/

/-- A call that answers in word 0, beside the specification. Its input is the bytes, a signature with the message after
it, and the words, with the key in the first four. The call is a variable, or Lean's kernel would run it. -/
noncomputable def answers (call : Sizes → (Nat → UInt8) × (Nat → UInt64) → (w : UInt64) × Mem w) :
    LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64)) Bool where
  specification s i := decide (128 ≤ s.words.toNat ∧ 7856 ≤ s.bytes.toNat) &&
    Spec.SlhDsa.verify (HashList.held i.2) ((bytes s.bytes.toNat i.1).slice 0 7856)
      ((bytes s.bytes.toNat i.1).slice 7856 (s.bytes.toNat - 7856))
  running s i := (call s i).2.read 0 == 1
  rounds s i := (call s i).2.rounds
  budget s := most s.bytes.toNat

/-- The linked call `lean_boot_signature_verify` beside its specification. -/
noncomputable def verifier : LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64)) Bool :=
  answers fun s i => ⟨s.words, verifyCall s.bytes s.words (input s.bytes i.1) (s.mem i.2)⟩

theorem held_nodes (m : Mem w) : HashList.held m.read = node m 0 ++ node m 2 := by
  simp only [HashList.held, node, little, List.range, List.range.loop, List.map, List.cons_append, List.nil_append,
    Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd]

theorem verified (s : Sizes) (i : (Nat → UInt8) × (Nat → UInt64)) :
    Says (verifyCall s.bytes s.words (input s.bytes i.1) (s.mem i.2))
      (decide (128 ≤ s.words.toNat ∧ 7856 ≤ s.bytes.toNat) &&
        Spec.SlhDsa.verify (HashList.held i.2) ((bytes s.bytes.toNat i.1).slice 0 7856)
          ((bytes s.bytes.toNat i.1).slice 7856 (s.bytes.toNat - 7856))) (most s.bytes.toNat) := by
  have d := verify_did (input s.bytes i.1) (s.mem i.2)
  have e : HashList.held (s.mem i.2).read = HashList.held i.2 :=
    HashList.held_congr fun j hj => s.mem_read _ (by omega)
  have r : (s.mem i.2).rounds = 0 := rfl
  unfold signature message at d
  rw [input_view, ← held_nodes, e, r, Nat.zero_add] at d
  unfold verifyCall
  rw [HashList.after_is]
  exact d

theorem answers_kept {call : Sizes → (Nat → UInt8) × (Nat → UInt64) → (w : UInt64) × Mem w}
    (h : ∀ s i, Says (call s i).2 (decide (128 ≤ s.words.toNat ∧ 7856 ≤ s.bytes.toNat) &&
      Spec.SlhDsa.verify (HashList.held i.2) ((bytes s.bytes.toNat i.1).slice 0 7856)
        ((bytes s.bytes.toNat i.1).slice 7856 (s.bytes.toNat - 7856))) (most s.bytes.toNat)) :
    (answers call).Promise where
  equal s i := (h s i).answer
  bounded s i := (h s i).work

theorem verifier_kept : verifier.Promise := answers_kept verified

end LeanBoot.Core.SlhDsa

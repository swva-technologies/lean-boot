-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Crc32
import LeanBoot.Refinement.DeviceTree
import LeanBoot.Spec.Crc32

/-!
# CRC-32: the core keeps its promises

`updater` is the linked call beside its specification. `checksum` is what the firmware makes of
it: the checksum of several pieces of memory, one call for each.
-/

namespace LeanBoot.Core

/-- How much memory a caller hands over to a core that reads. -/
structure Sizes where
  /-- The bytes to read. -/
  bytes : UInt64
  /-- The words for the answer. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat

/-- The words as the caller left them: anything at all. -/
def Sizes.mem (s : Sizes) (earlier : Nat → UInt64) : Mem s.words :=
  ⟨Array.ofFn fun i : Fin s.words.toNat => earlier i, by simp, s.enough, 0⟩

theorem Sizes.mem_read (s : Sizes) (earlier : Nat → UInt64) {j : Nat} (h : j < 32) :
    (s.mem earlier).read j = earlier j := by
  have := s.enough
  have h' : j < s.words.toNat := by omega
  simp [Sizes.mem, Mem.read, Array.getD, h']

namespace Crc32

open LeanBoot.Partition (crcBit crc32)
open LeanBoot.Core.DeviceTree (bytes input input_view)

variable {n w : UInt64}

theorem bit_eq (c : UInt32) : bit c.toUInt64 = (crcBit c).toUInt64 := by
  have h : c.toUInt64 &&& 1 = 1 ↔ c &&& 1 = 1 := by
    rw [← UInt64.toNat_inj, ← UInt32.toNat_inj]; simp
  have e : c.toUInt64 >>> 1 = (c >>> 1).toUInt64 := by
    rw [← UInt64.toNat_inj]; simp
  unfold bit crcBit
  by_cases o : c &&& 1 = 1
  · rw [ite_eq_left (h.mpr o), ite_eq_left o, e]
    rw [← UInt64.toNat_inj]; simp
  · rw [ite_eq_right (mt h.mp o), ite_eq_right o, e]

theorem step_eq (c : UInt32) (b : UInt8) :
    step c.toUInt64 (UInt64.ofNat b.toNat) = (Spec.Crc32.step c b).toUInt64 := by
  have e : c.toUInt64 ^^^ UInt64.ofNat b.toNat = (c ^^^ b.toUInt32).toUInt64 := by
    have := b.toNat_lt
    rw [← UInt64.toNat_inj]
    simp only [UInt64.toNat_xor, UInt32.toNat_toUInt64, UInt32.toNat_xor, UInt8.toNat_toUInt32,
      UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
  unfold step Spec.Crc32.step
  simp only [e, bit_eq]

theorem flip_eq (c : UInt32) : c.toUInt64 ^^^ 0xffffffff = (~~~ c).toUInt64 := by
  have h : ~~~ c = c ^^^ 0xffffffff := UInt32.xor_neg_one.symm
  rw [h, ← UInt64.toNat_inj]; simp

theorem mask_eq (x : UInt64) : x &&& 0xffffffff = x.toUInt32.toUInt64 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and]
  show x.toNat &&& (2 ^ 32 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]; simp

theorem slice_succ (b : Bytes) (p k : Nat) :
    b.slice p (k + 1) = b.slice p k ++ [b.byte (p + k)] := by
  simp [Bytes.slice, List.range_succ]

/-- What a call does. -/
theorem update_did (t : Input n) (m : Mem w) :
    (update t m).read 0 =
      (Spec.Crc32.goOn (m.read 0).toUInt32 (t.view.slice 0 n.toNat)).toUInt64 ∧
    (update t m).rounds ≤ m.rounds + n.toNat := by
  let start := ~~~ (m.read 0).toUInt32
  have l := loop_rule (w := w)
    (round := fun i m => .again (i + 1) (m.put 0 (step (m.word 0) (t.at i))))
    (P := fun left i m' => i.toNat + left = n.toNat ∧ m'.rounds = m.rounds + i.toNat ∧
      m'.read 0 = ((t.view.slice 0 i.toNat).foldl Spec.Crc32.step start).toUInt64)
    (Q := fun m' => m'.rounds = m.rounds + n.toNat ∧
      m'.read 0 = ((t.view.slice 0 n.toNat).foldl Spec.Crc32.step start).toUInt64)
    (most := n) (x := 0)
    (m := m.put 0 ((m.word 0 &&& 0xffffffff) ^^^ 0xffffffff))
    (fun left i m' ⟨h1, h2, h3⟩ => by
      have e : (i + 1).toNat = i.toNat + 1 := by
        have := n.toNat_lt; simp only [UInt64.toNat_add, UInt64.toNat_ofNat]; omega
      refine ⟨by omega, by simp only [Mem.rounds_put, Mem.rounds_tick]; omega, ?_⟩
      have b : t.at i = UInt64.ofNat (t.view.byte (0 + i.toNat)).toNat := by
        rw [Nat.zero_add, ← at_eq]; simp
      rw [e, slice_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, b]
      simp only [Mem.read_put, Mem.word_eq, Mem.read_tick, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.zero_mod, ite_true]
      rw [h3, step_eq])
    (fun i m' ⟨h1, h2, h3⟩ => by
      have e : i.toNat = n.toNat := h1
      rw [e] at h2 h3
      exact ⟨h2, h3⟩)
    ⟨by simp, by simp, by
      rw [Mem.read_put, ite_eq_left (by decide), Mem.word_eq, mask_eq, flip_eq]; rfl⟩
  unfold update
  refine ⟨?_, Nat.le_of_eq l.1⟩
  simp only [Mem.read_put, Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.zero_mod, ite_true]
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.zero_mod] at l
  rw [l.2, flip_eq]; rfl

/-- The linked call `lean_boot_crc32_update` beside its specification. Its input is the bytes
and what the words held, the checksum so far among them. -/
noncomputable def updater : LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64)) UInt64 where
  specification s i :=
    (Spec.Crc32.goOn (i.2 0).toUInt32 ((bytes s.bytes.toNat i.1).slice 0 s.bytes.toNat)).toUInt64
  running s i := (updateCall s.bytes s.words (input s.bytes i.1) (s.mem i.2)).read 0
  rounds s i := (updateCall s.bytes s.words (input s.bytes i.1) (s.mem i.2)).rounds
  budget s := s.bytes.toNat

theorem updater_kept : updater.Promise where
  equal s i := by
    have := (update_did (input s.bytes i.1) (s.mem i.2)).1
    rw [input_view, s.mem_read _ (by decide)] at this
    exact this
  bounded s i := by
    have := (update_did (input s.bytes i.1) (s.mem i.2)).2
    exact Nat.le_trans this (Nat.le_of_eq (Nat.zero_add _))

/-- The checksum of some pieces of memory, one after the other, each less than 2^64 bytes
long. The firmware makes one call for each. -/
noncomputable def checksum (pieces : List Bytes) : UInt64 :=
  pieces.foldl (init := 0) fun c piece =>
    updater.running ⟨UInt64.ofNat piece.size, 32, by decide⟩ (piece.byte, fun _ => c)

theorem checksum_eq {pieces : List Bytes} (small : ∀ p ∈ pieces, p.size < 2 ^ 64) :
    checksum pieces = (crc32 (pieces.flatMap fun p => p.slice 0 p.size)).toUInt64 := by
  have go : ∀ (pieces : List Bytes) (c : UInt32), (∀ p ∈ pieces, p.size < 2 ^ 64) →
      pieces.foldl (init := c.toUInt64) (fun c piece =>
        updater.running ⟨UInt64.ofNat piece.size, 32, by decide⟩ (piece.byte, fun _ => c)) =
      (Spec.Crc32.goOn c (pieces.flatMap fun p => p.slice 0 p.size)).toUInt64 := by
    intro pieces
    induction pieces with
    | nil => intro c _; simp [Spec.Crc32.goOn]
    | cons p ps ih =>
      intro c h
      have e : (UInt64.ofNat p.size).toNat = p.size := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (h p List.mem_cons_self)]
      have s : (bytes p.size p.byte).slice 0 p.size = p.slice 0 p.size := by
        refine List.map_congr_left fun i hi => ?_
        have := List.mem_range.mp hi
        simp [bytes, this]
      rw [List.foldl_cons, List.flatMap_cons, Spec.Crc32.goOn_append,
        ← ih _ fun q hq => h q (List.mem_cons_of_mem _ hq), updater_kept.equal]
      simp only [updater, e, s, UInt32.toUInt32_toUInt64]
  exact go pieces 0 small

end Crc32

end LeanBoot.Core

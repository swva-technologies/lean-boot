-- SPDX-License-Identifier: MIT
import LeanBoot.Devices.Refinement

/-!
# What devices say: the promises are kept
-/

namespace LeanBoot.Core.Devices

open Spec.Devices (State Key Ask)

/-! ## What the promises for devices ask -/

/-- The decisions, as the linked calls make them. -/
def rules : LeanBoot.Devices.Rules :=
  ⟨features, blockSize, blocks, largest, refusal, sector, piece, whole, inside, beside⟩

theorem known_bits (kind : Nat) : (Spec.Devices.known kind).testBit 32 = true ∧
    ∀ b ∈ LeanBoot.Devices.unwanted, (Spec.Devices.known kind).testBit b = false := by
  unfold Spec.Devices.known
  split <;> decide

/-- What is known of the size of a disk's blocks and their number. -/
theorem disk_facts {features stated : UInt64} (h : blockSize features stated ≠ 0)
    (sectors : UInt64) :
    ((blockSize features stated).toNat = 512 ∨ (blockSize features stated).toNat = 4096) ∧
      (blocks (blockSize features stated) sectors).toNat * (blockSize features stated).toNat
        ≤ 512 * sectors.toNat := by
  have h : (blockSize features stated).toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  rw [blocks_eq]
  have two : (blockSize features stated).toNat = 512 ∨
      (blockSize features stated).toNat = 4096 := by
    rw [blockSize_eq] at h ⊢
    unfold Spec.Devices.blockSize at h ⊢
    repeat' split at h
    all_goals simp_all
  refine ⟨two, ?_⟩
  unfold Spec.Devices.blocks
  rcases two with e | e <;> rw [e] <;> split <;> omega

theorem rules_kept : LeanBoot.Devices.Promise rules where
  features_right kind offered h := by
    have e : (rules.features kind offered).toNat = _ := features_eq kind offered
    have h : (rules.features kind offered).toNat ≠ 0 := fun x => h (UInt64.toNat_inj.mp x)
    rw [e] at h ⊢
    unfold Spec.Devices.features at h ⊢
    split at h
    next o =>
      rw [ite_eq_left o]
      have k := known_bits kind.toNat
      refine ⟨fun b x => ?_, ?_, fun b m => ?_⟩
      · rw [Nat.testBit_and, Bool.and_eq_true] at x; exact x.1
      · rw [Nat.testBit_and, Bool.and_eq_true]; exact ⟨o, k.1⟩
      · rw [Nat.testBit_and, k.2 b m, Bool.and_false]
    next => exact absurd rfl h
  blocks_right _ _ sectors h := disk_facts h sectors
  transfer_on_disk blocks size first length h := by
    have h : (rules.refusal blocks size first length).toNat = 0 := by rw [h]; rfl
    rw [show (rules.refusal blocks size first length).toNat = _ from refusal_eq ..] at h
    unfold Spec.Devices.refusal at h
    repeat' split at h
    all_goals first | omega | contradiction
  requests_right features stated sectors room most first length done := by
    intro size largest bytes hs hl hr hd hm
    have two := disk_facts hs sectors
    have el : largest.toNat = _ := largest_eq size features room most
    have eb : bytes.toNat = _ := piece_eq largest (length - done)
    have ec : (rules.sector size first done).toNat = _ := sector_eq size first done
    have en : (rules.blocks size sectors).toNat = _ := blocks_eq size sectors
    have er : (rules.refusal (rules.blocks size sectors) size first length).toNat = _ :=
      refusal_eq (rules.blocks size sectors) size first length
    rw [hr, en] at er
    have hl : largest.toNat ≠ 0 := fun x => hl (UInt64.toNat_inj.mp x)
    have es : (blockSize features stated).toNat = size.toNat := rfl
    rw [es] at two
    have left : (length - done).toNat = length.toNat - done.toNat := by
      have := length.toNat_lt
      numbers; omega
    rw [left] at eb
    simp only [UInt64.le_iff_toNat_le, ec, eb]
    rw [el] at hl ⊢
    clear el ec en eb hs hr es left
    have := length.toNat_lt
    generalize size.toNat = size at *
    unfold Spec.Devices.largest at hl ⊢
    generalize hq : (if features.toNat.testBit 1 = true ∧ most.toNat < room.toNat
      then most.toNat else room.toNat) = q at hl ⊢
    have q1 : q ≤ room.toNat := by rw [← hq]; split <;> omega
    have q2 : features.toNat.testBit 1 = true → q ≤ most.toNat := fun t => by
      rw [← hq]; simp only [t, true_and]; split <;> omega
    clear hq
    unfold Spec.Devices.refusal Spec.Devices.blocks at er
    unfold Spec.Devices.piece Spec.Devices.sector
    have two := two.1
    dsimp only at hl ⊢
    rcases two with rfl | rfl
    all_goals
      simp only [Nat.reduceEqDiff, ite_false, false_or, ne_eq, not_false_eq_true, and_true,
        Nat.reduceDiv, Nat.reducePow] at er hl ⊢
      repeat' split at er
      all_goals first
        | contradiction
        | (refine ⟨?_, ?_, ?_, ?_, fun t => ?_, ?_, ?_⟩ <;> first | omega | (have := q2 t; omega))
  whole_right writable length status h := by
    have h : (rules.whole writable length status).toNat = 1 := by rw [h]; rfl
    rw [show (rules.whole writable length status).toNat = _ from whole_eq ..] at h
    unfold Spec.Devices.whole at h
    split at h
    next x => exact ⟨UInt64.toNat_inj.mp x.1, UInt64.toNat_inj.mp x.2⟩
    next => contradiction
  inside_right at_ size start length h := by
    have h : (rules.inside at_ size start length).toNat = 1 := by rw [h]; rfl
    rw [show (rules.inside at_ size start length).toNat = _ from inside_eq ..] at h
    unfold Spec.Devices.inside at h
    split at h
    · assumption
    · contradiction
  beside_right at_ size start length h z := by
    have h := congrArg UInt64.toNat h
    have z : at_.toNat ≠ 0 := fun x => z (UInt64.toNat_inj.mp x)
    rw [show (rules.beside at_ size start length).toNat = _ from beside_eq ..] at h
    unfold Spec.Devices.beside Spec.Devices.pageFrom at h
    unfold Span.Apart
    dsimp only
    repeat' split at h
    all_goals omega

end LeanBoot.Core.Devices

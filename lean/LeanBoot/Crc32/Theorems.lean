-- SPDX-License-Identifier: MIT
import LeanBoot.Crc32.Refinement

/-!
# CRC-32: a checksum in pieces is the checksum of the whole
-/

namespace LeanBoot.Spec.Crc32

open LeanBoot.Partition (crcBit crc32)

theorem goOn_start (bytes : List UInt8) : goOn 0 bytes = crc32 bytes := rfl

theorem goOn_append (before : UInt32) (a b : List UInt8) :
    goOn before (a ++ b) = goOn (goOn before a) b := by
  simp [goOn]

end LeanBoot.Spec.Crc32

/-!
# CRC-32: what the firmware makes of the linked call
-/

namespace LeanBoot.Core

namespace Crc32

open LeanBoot.Partition (crcBit crc32)
open LeanBoot.Core.DeviceTree (bytes input input_view)

variable {n w : UInt64}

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

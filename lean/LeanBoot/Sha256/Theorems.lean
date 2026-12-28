-- SPDX-License-Identifier: MIT
import LeanBoot.Sha256.Refinement

/-!
# SHA-256: what the firmware makes of the linked calls
-/

namespace LeanBoot.Core.Sha256

open LeanBoot.Spec.Sha256 (progress)
open LeanSha256.Spec (digest)
open LeanBoot.Core.DeviceTree (bytes)

/-- The hash of some pieces of memory, one after the other, each less than 2^64 bytes long. The
firmware makes one call to start, one for each piece and one to finish. `others` is what the words that hold
no part of the message hold before each call, which does not matter. -/
noncomputable def hash (words : UInt64) (enough : 32 ≤ words.toNat) (pieces : List Bytes)
    (others : Nat → UInt64) : List UInt64 :=
  let words13 := fun (l : List UInt64) j => if j < 13 then l.getD j 0 else others j
  let held := pieces.foldl (init := starter.running ⟨0, words, enough⟩ others) fun l piece =>
    (List.range 13).map (updateCall (.ofNat piece.size) words
      (DeviceTree.input (.ofNat piece.size) piece.byte)
      (Sizes.mem ⟨.ofNat piece.size, words, enough⟩ (words13 l))).read
  (List.range 4).map (finishCall words (Sizes.mem ⟨0, words, enough⟩ (words13 held))).read

/-- It is the hash of all of them as one message. -/
theorem hash_eq {words : UInt64} (enough : 32 ≤ words.toNat) {pieces : List Bytes}
    (small : ∀ p ∈ pieces, p.size < 2 ^ 64) (others : Nat → UInt64) :
    hash words enough pieces others =
      (List.range 4).map (digest (pieces.flatMap fun p => p.slice 0 p.size)).word := by
  have go : ∀ (pieces : List Bytes) (a : List UInt8), (∀ p ∈ pieces, p.size < 2 ^ 64) →
      pieces.foldl (init := progress a) (fun l piece =>
        (List.range 13).map (updateCall (.ofNat piece.size) words
          (DeviceTree.input (.ofNat piece.size) piece.byte)
          (Sizes.mem ⟨.ofNat piece.size, words, enough⟩
            fun j => if j < 13 then l.getD j 0 else others j)).read) =
      progress (a ++ pieces.flatMap fun p => p.slice 0 p.size) := by
    intro pieces
    induction pieces with
    | nil => intro a _; simp
    | cons p ps ih =>
      intro a h
      have e : (UInt64.ofNat p.size).toNat = p.size := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (h p List.mem_cons_self)]
      have s : (bytes p.size p.byte).slice 0 p.size = p.slice 0 p.size := by
        refine List.map_congr_left fun i hi => ?_
        have := List.mem_range.mp hi
        simp [bytes, this]
      have k := adder_kept.equal ⟨.ofNat p.size, words, enough⟩ (a, p.byte, others)
      simp only [adder, e, s] at k
      rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc,
        ← ih _ fun q hq => h q (List.mem_cons_of_mem _ hq), ← k]
      rfl
  have k := ender_kept.equal ⟨0, words, enough⟩
    (pieces.flatMap fun p => p.slice 0 p.size, others)
  unfold hash
  simp only
  rw [starter_kept.equal]
  have g := go pieces [] small
  rw [List.nil_append] at g
  simp only [starter]
  rw [g]
  exact k

end LeanBoot.Core.Sha256

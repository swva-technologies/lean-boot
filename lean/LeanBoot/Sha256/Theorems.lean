-- SPDX-License-Identifier: MIT
import LeanBoot.Sha256.Refinement

/-!
# SHA-256: the constants are the standard's, and what the firmware makes of the linked calls

The two proofs about the constants are Odo's (decision D63), Copyright (c) 2026 Adam Hall, under the same
license.
-/

namespace LeanBoot.Spec.Sha256

/-! ## Constants (sections 4.2.2 and 5.3.3) -/

/-- The round constants are the first 32 bits of the fractional parts of the
cube roots of the first 64 primes: `n` is `2 ^ 32` times the root of `p`,
rounded down, for the whole part `n / 2 ^ 32`. -/
theorem constants_eq_cubeRoots :
    (primesBelow 312).length = 64 ∧ constants.length = 64 ∧
      ((primesBelow 312).zip constants).all (fun (p, k) => (List.range 7).any fun whole =>
        let n := whole * 2 ^ 32 + k.toNat
        n ^ 3 ≤ p * 2 ^ 96 ∧ p * 2 ^ 96 < (n + 1) ^ 3) = true := by
  decide +kernel

/-- The initial hash value is the first 32 bits of the fractional parts of the
square roots of the first 8 primes. -/
theorem initial_eq_squareRoots :
    (primesBelow 20).length = 8 ∧
      ((primesBelow 20).zip initial.words).all (fun (p, k) => (List.range 5).any fun whole =>
        let n := whole * 2 ^ 32 + k.toNat
        n ^ 2 ≤ p * 2 ^ 64 ∧ p * 2 ^ 64 < (n + 1) ^ 2) = true := by
  decide +kernel

end LeanBoot.Spec.Sha256

namespace LeanBoot.Core.Sha256

open LeanBoot.Spec.Sha256 (State digest progress)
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

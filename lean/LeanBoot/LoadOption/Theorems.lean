-- SPDX-License-Identifier: MIT
import LeanBoot.LoadOption.Refinement

/-!
# Load options: the core keeps its promises

`find` is what the firmware makes of the answer of the linked call.
-/

namespace LeanBoot.Core.LoadOption

open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Spec.LoadOption (Answer ending pathLength)
open Mem (word put)

variable {n w : UInt64} {m : Mem w}

/-! ## The promises -/

/-- Bytes after the end of an option are none. -/
def cut (b : Bytes) : Bytes := bytes b.size b.byte

/-- What the firmware makes of an option. No variable has 2^64 bytes, so there is nothing to run for
one. -/
noncomputable def find (b : Bytes) : Option (Span × Span) :=
  if b.size < 2 ^ 64 then
    match reader.running ⟨.ofNat b.size, 32, by decide⟩ (b.byte, fun _ => 0) with
    | .starts path options => some (path, options)
    | _ => none
  else none

theorem path_right {b : Bytes} {start length : Nat} : ∀ {nodes at_ path : Nat},
    pathLength b start length nodes at_ = some path →
    4 ≤ path ∧ path ≤ length ∧ b.little (start + path - 4) 2 = 0xff7f ∧
      b.little (start + path - 2) 2 = 4 := by
  intro nodes
  induction nodes with
  | zero => intro at_ path h; cases h
  | succ nodes ih =>
    intro at_ path h
    unfold pathLength at h
    dsimp only at h
    split at h
    next => cases h
    next c =>
      split at h
      next d =>
        split at h
        next e =>
          cases h
          refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [show start + (at_ + 4) - 4 = start + at_ by omega]; exact d
          · rw [show start + (at_ + 4) - 2 = start + at_ + 2 by omega]; exact e
        next => cases h
      next => exact ih h

theorem cut_little {b : Bytes} : ∀ {k p : Nat}, p + k ≤ b.size → (cut b).little p k = b.little p k := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro p h
    simp only [Bytes.little]
    rw [ih (by omega)]
    have : (cut b).byte p = b.byte p := ite_eq_left (show p < b.size by omega)
    rw [this]

theorem find_right {b : Bytes} {path options : Span} (h : find b = some (path, options)) :
    ∃ k, 8 + 2 * k ≤ b.size ∧ path.start = 8 + 2 * k ∧ options.start + options.length = b.size ∧
      path.start + path.length ≤ options.start ∧ 4 ≤ path.length ∧
      b.little (path.start + path.length - 4) 2 = 0xff7f ∧
      b.little (path.start + path.length - 2) 2 = 4 ∧ b.little 0 4 % 2 = 1 := by
  unfold find at h
  split at h
  next lt =>
    rw [reader_kept.equal] at h
    have e : (UInt64.ofNat b.size).toNat = b.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]
    have r : reader.specification ⟨.ofNat b.size, 32, by decide⟩ (b.byte, fun _ => 0) =
        Spec.LoadOption.read (cut b) := by
      show Spec.LoadOption.read (bytes (UInt64.ofNat b.size).toNat b.byte) = _
      rw [e]; rfl
    rw [r] at h
    unfold Spec.LoadOption.read at h
    cases c : ending (cut b) with
    | none => rw [c] at h; cases h
    | some k =>
      have hk := (List.find?_range_eq_some.mp c).2.1
      rw [show (cut b).size = b.size from rfl, List.mem_range] at hk
      rw [c, show (cut b).size = b.size from rfl] at h
      dsimp only at h
      by_cases l : b.size < 8 + 2 * k + (cut b).little 4 2
      · rw [ite_eq_left l] at h; cases h
      · rw [ite_eq_right l] at h
        cases d : pathLength (cut b) (8 + 2 * k) ((cut b).little 4 2) ((cut b).little 4 2 / 4 + 1) 0 with
        | none => rw [d] at h; cases h
        | some p =>
          rw [d] at h
          dsimp only at h
          obtain ⟨p1, p2, p3, p4⟩ := path_right d
          by_cases g : Spec.LoadOption.boots (cut b) = true
          · rw [ite_eq_left g] at h
            cases h
            simp only [Spec.LoadOption.boots, decide_eq_true_eq] at g
            have g := g.1
            rw [cut_little (by omega)] at p3 p4 g
            exact ⟨k, by omega, rfl, by dsimp only; omega, by dsimp only; omega, p1, p3, p4, g⟩
          · rw [ite_eq_right g] at h; cases h
  next => cases h

theorem find_kept : LeanBoot.LoadOption.Promise find where
  inside b path options h := by
    obtain ⟨k, h1, h2, h3, h4, -⟩ := find_right h
    exact ⟨by unfold Span.Inside; omega, by unfold Span.Inside; omega, .inl h4⟩
  path_ends b path options h := by
    obtain ⟨k, h1, h2, h3, h4, h5, h6, h7, -⟩ := find_right h
    refine ⟨h5, ?_⟩
    simp only [Bytes.little] at h6 h7
    have b0 := (b.byte (path.start + path.length - 4)).toNat_lt
    have b2 := (b.byte (path.start + path.length - 2)).toNat_lt
    have eq : ∀ {x : UInt8} {y : UInt8}, x.toNat = y.toNat → x = y := UInt8.toNat_inj.mp
    simp only [Bytes.slice, List.range, List.range.loop, List.map_cons, List.map_nil, Nat.add_zero]
    rw [show path.start + path.length - 4 + 2 = path.start + path.length - 2 by omega,
      show path.start + path.length - 4 + 3 = path.start + path.length - 2 + 1 by omega]
    rw [eq (x := b.byte (path.start + path.length - 4)) (y := 0x7f) (by simp; omega),
      eq (x := b.byte (path.start + path.length - 4 + 1)) (y := 0xff) (by simp; omega),
      eq (x := b.byte (path.start + path.length - 2)) (y := 4) (by simp; omega),
      eq (x := b.byte (path.start + path.length - 2 + 1)) (y := 0) (by simp; omega)]
  active b path options h := by
    obtain ⟨k, -, -, -, -, -, -, -, h⟩ := find_right h
    exact h

end LeanBoot.Core.LoadOption

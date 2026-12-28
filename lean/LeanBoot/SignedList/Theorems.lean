-- SPDX-License-Identifier: MIT
import LeanBoot.HashList.Theorems
import LeanBoot.SignedList.Refinement

/-!
# The decision about a program keeps its promise

`allows` is what the firmware does with three linked calls: the one that looks at what surrounds the signed list, the
one that checks a signature, and the one that looks in a list.
-/

namespace LeanBoot.Core.SignedList

open LeanBoot.Core.DeviceTree (bytes)
open LeanBoot.Core.Authenticode (bytes_little)
open LeanBoot.Core.HashList (packed held_packed look look_iff held_congr)
open LeanBoot.SecureBoot (Listed Counts rest DecisionPromise)

/-- What the firmware does with the call that looks at what surrounds the list. No caller can hold 2^64 bytes. -/
noncomputable def fitting (lowest : UInt64) (file : Bytes) : Bool :=
  if file.size < 2 ^ 64 then fitter.running ⟨.ofNat file.size, 32, by decide⟩ (file.byte, fun _ => lowest) else false

/-- What it does with the call that checks a signature. A key has 32 bytes. -/
noncomputable def signed (key : List UInt8) (file : Bytes) : Bool :=
  if file.size < 2 ^ 64 then
    SlhDsa.verifier.running ⟨.ofNat file.size, 128, by decide⟩ (file.byte, fun j => if j < 4 then packed key j else 0)
  else false

/-- Whether a program with this hash may start, as the firmware finds out. -/
noncomputable def allows (image : Bytes) (key : List UInt8) (lowest : UInt64) (file : Option Bytes)
    (hash : List UInt8) : Bool :=
  let has := look 32 (by decide) fun _ => 0
  has image hash || file.any fun file => fitting lowest file && signed key file && has (rest file) hash

theorem slice_bytes {b : Bytes} {p k : Nat} (h : p + k ≤ b.size) : (bytes b.size b.byte).slice p k = b.slice p k :=
  List.map_congr_left fun j hj => by
    have := List.mem_range.mp hj
    exact ite_eq_left (show p + j < b.size by omega)

theorem fits_iff (lowest : Nat) (file : Bytes) : Spec.SignedList.fits lowest file = true ↔
    7880 ≤ file.size ∧ file.size ≤ 16384 ∧ file.little 7856 8 = 0x622d6e61656c0000 ∧
      file.little 7864 8 = 0x7473696c20746f6f ∧ lowest ≤ file.little 7872 8 := by
  unfold Spec.SignedList.fits
  exact decide_eq_true_iff

theorem fitting_iff (lowest : UInt64) (file : Bytes) :
    fitting lowest file = true ↔ Spec.SignedList.fits lowest.toNat file = true := by
  unfold fitting
  by_cases c : file.size < 2 ^ 64
  · have s : fitter.specification ⟨.ofNat file.size, 32, by decide⟩ (file.byte, fun _ => lowest) =
        Spec.SignedList.fits lowest.toNat (bytes file.size file.byte) := by
      simp only [fitter, answers]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt c]
    have size : (bytes file.size file.byte).size = file.size := rfl
    rw [ite_eq_left c, fitter_kept.equal, s, fits_iff, fits_iff, size]
    by_cases h : 7880 ≤ file.size
    · rw [bytes_little (by omega), bytes_little (by omega), bytes_little (by omega)]
    · exact ⟨fun x => absurd x.1 h, fun x => absurd x.1 h⟩
  · rw [ite_eq_right c, fits_iff]
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h.2.1 (by omega)⟩

theorem signed_eq {key : List UInt8} {file : Bytes} (hk : key.length = 32) (h : 7856 ≤ file.size)
    (h' : file.size < 2 ^ 64) : signed key file = Spec.SignedList.signed key file := by
  have s : SlhDsa.verifier.specification ⟨.ofNat file.size, 128, by decide⟩
      (file.byte, fun j => if j < 4 then packed key j else 0) = Spec.SignedList.signed key file := by
    have hw : (128 : UInt64).toNat = 128 := by decide
    simp only [SlhDsa.verifier, SlhDsa.answers]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h', hw, decide_eq_true ⟨Nat.le_refl _, h⟩, Bool.true_and,
      held_congr (b := packed key) fun i hi => ite_eq_left hi, held_packed hk, slice_bytes (by omega),
      slice_bytes (by omega)]
    rfl
  unfold signed
  rw [ite_eq_left h', SlhDsa.verifier_kept.equal, s]

theorem counts_iff {key : List UInt8} (hk : key.length = 32) (lowest : UInt64) (file : Bytes) :
    (fitting lowest file && signed key file) = true ↔ Counts Spec.SlhDsa.verify key lowest file := by
  rw [Bool.and_eq_true, fitting_iff, fits_iff]
  constructor
  · intro ⟨⟨a, b, c, d, e⟩, s⟩
    rw [signed_eq hk (by omega) (by omega)] at s
    exact ⟨⟨a, b⟩, s, ⟨c, d⟩, e⟩
  · intro ⟨⟨a, b⟩, s, ⟨c, d⟩, e⟩
    exact ⟨⟨a, b, c, d, e⟩, (signed_eq hk (by omega) (by omega)).trans s⟩

theorem look_listed (list : Bytes) (hash : List UInt8) :
    look 32 (by decide) (fun _ => 0) list hash = true ↔ Listed list hash :=
  (HashList.checks_kept 32 (by decide) fun _ => 0).allows_right list hash

theorem allows_iff {key : List UInt8} (hk : key.length = 32) (image : Bytes) (lowest : UInt64) (file : Option Bytes)
    (hash : List UInt8) : allows image key lowest file hash = true ↔
      Listed image hash ∨ ∃ f, file = some f ∧ Counts Spec.SlhDsa.verify key lowest f ∧ Listed (rest f) hash := by
  unfold allows
  rw [Bool.or_eq_true, look_listed]
  refine or_congr_right ?_
  cases file with
  | none => simp
  | some f =>
    simp only [Option.any_some, Option.some.injEq, exists_eq_left']
    rw [Bool.and_eq_true, counts_iff hk, look_listed]

/-- What stands in a list does not depend on what a `Bytes` says past its end. -/
theorem listed_same {a b : Bytes} (s : a.size = b.size) (h : ∀ i < a.size, a.byte i = b.byte i) (hash : List UInt8) :
    Listed a hash ↔ Listed b hash := by
  have e : bytes a.size a.byte = bytes b.size b.byte := by
    unfold bytes
    rw [← s]
    congr 1
    funext i
    by_cases c : i < a.size
    · rw [ite_eq_left c, ite_eq_left c, h i c]
    · rw [ite_eq_right c, ite_eq_right c]
  rw [← look_listed, ← look_listed, look_iff, look_iff, ← HashList.allows_bytes a, ← HashList.allows_bytes b, e]

theorem slice_byte {a b : Bytes} {p k : Nat} (h : a.slice p k = b.slice p k) {i : Nat} (hi : i < k) :
    a.byte (p + i) = b.byte (p + i) :=
  List.map_inj_left.mp h i (List.mem_range.mpr hi)

theorem rest_size (file : Bytes) : (rest file).size = file.size - 7880 := rfl

theorem rest_byte (file : Bytes) (i : Nat) : (rest file).byte i = file.byte (7856 + 24 + i) := by
  unfold rest; simp only [Nat.reduceAdd]

/-- The decision, as the linked calls make it. -/
theorem allows_kept : DecisionPromise Spec.SlhDsa.verify allows where
  allows_right image _ lowest file hash hk := allows_iff hk image lowest file hash
  signed_right image key lowest f f' hash hk c c' h := by
    have a := c.size; have a' := c'.size
    have s : f.size = f'.size := by
      have := congrArg List.length h
      rw [Sha256.slice_length, Sha256.slice_length] at this
      omega
    rw [← s] at h
    have l : Listed (rest f) hash ↔ Listed (rest f') hash :=
      listed_same (by rw [rest_size, rest_size, s]) (fun i hi => by
        rw [rest_size] at hi
        have := slice_byte h (i := 24 + i) (by omega)
        rwa [← Nat.add_assoc, ← rest_byte, ← rest_byte] at this) hash
    rw [Bool.eq_iff_iff, allows_iff hk, allows_iff hk]
    simp only [Option.some.injEq, exists_eq_left', c, c', true_and, l]

/-- The specification says the same. -/
theorem allows_eq {key : List UInt8} (hk : key.length = 32) (image : Bytes) (lowest : UInt64) (file : Option Bytes)
    (hash : List UInt8) : allows image key lowest file hash =
      Spec.SignedList.allows image key lowest.toNat file hash := by
  unfold allows Spec.SignedList.allows
  have l := fun list => Bool.eq_iff_iff.mpr (look_iff 32 (by decide) (fun _ => 0) list hash)
  simp only [l]
  cases file with
  | none => simp only [Option.any_none]
  | some f =>
    simp only [Option.any_some]
    have a := Bool.eq_iff_iff.mpr (fitting_iff lowest f)
    rw [a]
    by_cases c : Spec.SignedList.fits lowest.toNat f = true
    · have x := (fits_iff _ _).mp c
      have y := signed_eq (file := f) hk (by omega) (by omega)
      rw [y]
    · rw [Bool.eq_false_iff.mpr c, Bool.false_and, Bool.false_and, Bool.false_and, Bool.false_and]

end LeanBoot.Core.SignedList

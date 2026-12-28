-- SPDX-License-Identifier: MIT
import LeanBoot.SignedList.Impl
import LeanBoot.SignedList.Spec
import LeanBoot.SlhDsa.Refinement

/-!
# The signed list: the linked call

`fitter` is the linked call beside its specification.
-/

namespace LeanBoot.Core.SignedList

open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Core.HashList (long_eq)
open LeanBoot.Core.SlhDsa (Says)

variable {n w : UInt64}

theorem mark_low : (0x622d6e61656c0000 : UInt64).toNat = 0x622d6e61656c0000 := by decide

theorem mark_high : (0x7473696c20746f6f : UInt64).toNat = 0x7473696c20746f6f := by decide

theorem good_did (t : Input n) (lowest : UInt64) :
    good t lowest = Spec.SignedList.fits lowest.toNat t.view := by
  have a := long_eq t 7856 (by decide); have b := long_eq t 7864 (by decide); have c := long_eq t 7872 (by decide)
  unfold good Spec.SignedList.fits
  rw [decide_eq_decide, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj,
    ← UInt64.toNat_inj, mark_low, mark_high, a, b, c]
  exact Iff.rfl

theorem fits_did (t : Input n) (m : Mem w) :
    Says (fits t m) (Spec.SignedList.fits (m.read 0).toNat t.view) m.rounds := by
  have g := good_did t (Mem.word m 0)
  rw [Mem.word_eq] at g
  unfold fits
  rw [Mem.word_eq, show m.read (UInt64.toNat 0) = m.read 0 from rfl] at *
  rw [g]
  cases Spec.SignedList.fits (m.read 0).toNat t.view with
  | true => exact Says.yes m (Nat.le_refl _)
  | false => exact Says.no m (Nat.le_refl _)

/-- A call that answers in word 0, beside the specification. Its input is the bytes of the file, and the words, with
the lowest number in the first. The call is a variable, or Lean's kernel would run it. -/
noncomputable def answers (call : Sizes → (Nat → UInt8) × (Nat → UInt64) → (w : UInt64) × Mem w) :
    LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64)) Bool where
  specification s i := Spec.SignedList.fits (i.2 0).toNat (bytes s.bytes.toNat i.1)
  running s i := (call s i).2.read 0 == 1
  rounds s i := (call s i).2.rounds
  budget _ := 0

/-- The linked call `lean_boot_signed_list_fits` beside its specification. -/
noncomputable def fitter : LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64)) Bool :=
  answers fun s i => ⟨s.words, fitsCall s.bytes s.words (input s.bytes i.1) (s.mem i.2)⟩

theorem fitted (s : Sizes) (i : (Nat → UInt8) × (Nat → UInt64)) :
    Says (fitsCall s.bytes s.words (input s.bytes i.1) (s.mem i.2))
      (Spec.SignedList.fits (i.2 0).toNat (bytes s.bytes.toNat i.1)) 0 := by
  have d := fits_did (input s.bytes i.1) (s.mem i.2)
  rw [input_view, s.mem_read i.2 (by omega : 0 < 32)] at d
  unfold fitsCall
  rw [HashList.after_is]
  exact d

theorem answers_kept {call : Sizes → (Nat → UInt8) × (Nat → UInt64) → (w : UInt64) × Mem w}
    (h : ∀ s i, Says (call s i).2 (Spec.SignedList.fits (i.2 0).toNat (bytes s.bytes.toNat i.1)) 0) :
    (answers call).Promise where
  equal s i := (h s i).answer
  bounded s i := (h s i).work

theorem fitter_kept : fitter.Promise := answers_kept fitted

end LeanBoot.Core.SignedList

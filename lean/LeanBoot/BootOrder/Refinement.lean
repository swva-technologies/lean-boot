-- SPDX-License-Identifier: MIT
import LeanBoot.BootOrder.Impl
import LeanBoot.BootOrder.Spec
import LeanBoot.DeviceTree.Refinement.Linked

/-!
# What to boot: the linked call

`chooser` is the linked call beside its specification.
-/

namespace LeanBoot.Core.BootOrder

open LeanBoot.BootOrder
open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Spec.BootOrder (settings walk mostDisks)

variable {n d w : UInt64}

/-- What the number in word 0 says. -/
def told (x : UInt64) : Option Attempt :=
  if x.toNat < 65536 then some (.option x.toNat)
  else if 2 ^ 32 ≤ x.toNat ∧ x.toNat < 2 ^ 33 then some (.fallback (x.toNat - 2 ^ 32))
  else none

theorem attempt_did (next : Input n) (order : Input d) (disks i : UInt64) :
    told (attempt next order disks i) =
      Spec.BootOrder.attempt next.view order.view disks.toNat i.toNat := by
  have ln := little_lt next.view 2 0
  have hd := d.toNat_lt
  have hi := i.toNat_lt
  have two : (2 : UInt64).toNat = 2 := rfl
  have size : next.view.size = 2 ↔ n = 2 := by
    rw [← UInt64.toNat_inj]; exact Iff.rfl
  have d2 : (d / 2).toNat = d.toNat / 2 := by
    simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have len : ((List.range (d.toNat / 2)).map fun i => order.view.little (2 * i) 2).length = d.toNat / 2 := by
    simp
  have rest : ∀ i : UInt64, told (if i < d / 2 then order.half (2 * i)
      else if i - d / 2 < disks ∧ i - d / 2 < 4294967296 then 4294967296 + (i - d / 2) else 8589934592) =
      ((((List.range (d.toNat / 2)).map fun i => order.view.little (2 * i) 2).map Attempt.option) ++
        (List.range (min disks.toNat mostDisks)).map Attempt.fallback)[i.toNat]? := by
    intro i
    have hi := i.toNat_lt
    have t : i < d / 2 ↔ i.toNat < d.toNat / 2 := by rw [UInt64.lt_iff_toNat_lt, d2]
    by_cases c : i.toNat < d.toNat / 2
    · rw [ite_eq_left (t.mpr c), List.getElem?_append_left (by simpa using c)]
      have e : (2 * i).toNat = 2 * i.toNat := by
        simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
      have l := little_lt order.view 2 (2 * i.toNat)
      have h := half_eq order (2 * i) (by omega)
      rw [e] at h
      unfold told
      rw [h, ite_eq_left l]
      simp [c]
    · rw [ite_eq_right (mt t.mp c), List.getElem?_append_right (by simpa using c)]
      have e : (i - d / 2).toNat = i.toNat - d.toNat / 2 := by
        rw [UInt64.toNat_sub, d2]; omega
      simp only [List.length_map, List.length_range]
      generalize i.toNat - d.toNat / 2 = k at e
      have four : (4294967296 : UInt64).toNat = 4294967296 := rfl
      have t' : i - d / 2 < disks ∧ i - d / 2 < 4294967296 ↔ k < disks.toNat ∧ k < 4294967296 := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, e, four]
      unfold mostDisks
      by_cases c' : k < disks.toNat ∧ k < 4294967296
      · have x : (4294967296 + (i - d / 2)).toNat = 4294967296 + k := by
          rw [UInt64.toNat_add, four, e]; omega
        rw [ite_eq_left (t'.mpr c')]
        unfold told
        rw [x, ite_eq_right (by omega), ite_eq_left (by omega)]
        have : k < min disks.toNat (2 ^ 32) := by omega
        simp [this]
      · rw [ite_eq_right (mt t'.mp c')]
        have : ¬ k < min disks.toNat (2 ^ 32) := by omega
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
  unfold Spec.BootOrder.attempt Settings.attempts settings attempt
  rw [show order.view.size = d.toNat from rfl]
  dsimp only
  rw [List.append_assoc]
  by_cases c : n = 2
  · have one : (1 : UInt64).toNat = 1 := rfl
    have t : i < 1 ↔ i.toNat < 1 := by rw [UInt64.lt_iff_toNat_lt, one]
    rw [ite_eq_left (size.mpr c), ite_eq_left c]
    by_cases z : i.toNat < 1
    · have z' : i.toNat = 0 := by omega
      have h := half_eq next 0 (by decide)
      rw [ite_eq_left (t.mpr z), z']
      unfold told
      rw [h, show (0 : UInt64).toNat = 0 from rfl, ite_eq_left ln]
      rfl
    · have e : (i - 1).toNat = i.toNat - 1 := by rw [UInt64.toNat_sub, one]; omega
      rw [ite_eq_right (mt t.mp z), rest, e]
      simp only [Option.toList_some, List.map_cons, List.map_nil]
      rw [List.getElem?_append_right (l₁ := [_]) (by simp; omega)]
      rfl
  · rw [ite_eq_right (mt size.mp c), ite_eq_right c,
      ite_eq_right (by rw [UInt64.lt_iff_toNat_lt]; exact Nat.not_lt_zero _)]
    have := rest i
    simp only [Option.toList_none, List.map_nil, List.nil_append]
    rw [← this, UInt64.sub_zero]

/-! ## Beside the specification -/

/-- How much a caller hands over: the bytes of both variables, and words for the answer. -/
structure Sizes where
  /-- The bytes of `BootNext`. -/
  next : UInt64
  /-- Those of `BootOrder`. -/
  order : UInt64
  /-- The words. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat

/-- What is in them: both variables, the words, the number of disks and how many things failed. -/
abbrev Given := (Nat → UInt8) × (Nat → UInt8) × (Nat → UInt64) × UInt64 × UInt64

/-- The words after the linked call. -/
noncomputable def Sizes.call (s : Sizes) (g : Given) : Mem s.words :=
  attemptCall s.next s.order s.words g.2.2.2.1 g.2.2.2.2 (input s.next g.1) (input s.order g.2.1)
    ((⟨0, s.words, s.enough⟩ : LeanBoot.Core.Sizes).mem g.2.2.1)

/-- The linked call `lean_boot_boot_attempt`. It has no loop. -/
noncomputable def chooser : LeanBoot.Core Sizes Given (Option Attempt) where
  specification s g := Spec.BootOrder.attempt (bytes s.next.toNat g.1) (bytes s.order.toNat g.2.1)
    g.2.2.2.1.toNat g.2.2.2.2.toNat
  running s g := told ((s.call g).read 0)
  rounds s g := (s.call g).rounds
  budget _ := 0

theorem chooser_equal (s : Sizes) (g : Given) : chooser.running s g = chooser.specification s g := by
  have := attempt_did (input s.next g.1) (input s.order g.2.1) g.2.2.2.1 g.2.2.2.2
  rw [input_view, input_view] at this
  show told ((Mem.put _ 0 _).read 0) = _
  rw [Mem.read_put]
  exact (congrArg told (ite_eq_left rfl)).trans this

theorem chooser_kept : chooser.Promise where
  equal := chooser_equal
  bounded s g := Nat.le_of_eq (LeanBoot.Core.Sizes.mem_rounds ⟨0, s.words, s.enough⟩ g.2.2.1)

end LeanBoot.Core.BootOrder

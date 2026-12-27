-- SPDX-License-Identifier: MIT
import Cada.Heap.Refinement
import LeanBoot.MemoryMap.Refinement
import LeanBoot.SmallBlocks.Impl
import LeanBoot.SmallBlocks.Spec

/-!
# Small blocks of the pool: the linked calls

First the two calls that say which allocator a call is for. Then Cada's linked calls, on words that
hold the heap of a region: they answer as `Region.give` and `Region.back` say, and the words go on
holding that heap. Cada proves each of its calls, and nothing of that is proved again here.
-/

namespace LeanBoot.Core.SmallBlocks

open LeanBoot.MemoryMap LeanBoot.Spec.SmallBlocks
open LeanBoot.Core.MemoryMap (kind? kind_some)

/-! ## Which allocator a call is for -/

/-- A call in words. -/
inductive Ask where
  /-- `lean_boot_blocks_shares`. -/
  | shares (kind bytes : UInt64)
  /-- `lean_boot_blocks_offset`. -/
  | offset (base address : UInt64)

/-- What a call answers. -/
inductive Answer where
  /-- Whether the block comes from a region. -/
  | shares (yes : Bool)
  /-- Where the address is in the region, if it is in it. -/
  | offset (inside : Option Nat)

/-- What the calls should answer. A number that names no kind has no regions. -/
def Ask.means : Ask → Answer
  | .shares kind bytes =>
    .shares ((kind? kind).any fun kind =>
      Spec.SmallBlocks.shares kind && decide (bytes.toNat ≤ small))
  | .offset base address =>
    .offset (if base.toNat ≤ address.toNat ∧ address.toNat < base.toNat + size then
      some (address.toNat - base.toNat) else none)

/-- What the linked calls answer, as the caller reads it. -/
def Ask.run : Ask → Answer
  | .shares kind bytes => .shares (sharesCall kind bytes = 1)
  | .offset base address =>
    .offset (if offsetCall base address = 18446744073709551615 then none
      else some (offsetCall base address).toNat)

/-- The two calls, beside their specification. -/
def router : Core Unit Ask Answer where
  specification _ := Ask.means
  running _ := Ask.run
  rounds _ _ := 0
  budget _ := 0

theorem shares_eq (kind bytes : UInt64) : (sharesCall kind bytes = 1 : Bool) =
    (kind? kind).any fun kind =>
      Spec.SmallBlocks.shares kind && decide (bytes.toNat ≤ small) := by
  have le : bytes ≤ 4096 ↔ bytes.toNat ≤ small := UInt64.le_iff_toNat_le
  unfold sharesCall kind?
  by_cases h : bytes.toNat ≤ small
  · rw [ite_eq_left (le.mpr h), decide_eq_true h]
    by_cases k0 : kind = 0
    · rw [ite_eq_left k0, ite_eq_left k0]; rfl
    by_cases k2 : kind = 2
    · subst k2; rfl
    by_cases k4 : kind = 4
    · subst k4; rfl
    rw [ite_eq_right k0, ite_eq_right k2, ite_eq_right k4, ite_eq_right k0]
    repeat' split
    all_goals first | rfl | contradiction
  · rw [ite_eq_right (fun x => h (le.mp x)), decide_eq_false h]
    simp only [Bool.and_false, Option.any_false]
    rfl

theorem router_kept : router.Promise where
  equal _ ask := by
    cases ask with
    | shares kind bytes => exact congrArg Answer.shares (shares_eq kind bytes)
    | offset base address =>
      refine congrArg Answer.offset ?_
      have := base.toNat_lt
      have := address.toNat_lt
      have big : (18446744073709551615 : UInt64).toNat = 18446744073709551615 := rfl
      unfold offsetCall
      rw [show size = 262144 from rfl]
      by_cases h : base ≤ address
      · have sub := UInt64.toNat_sub_of_le _ _ h
        rw [UInt64.le_iff_toNat_le] at h
        have lt : address - base < 262144 ↔ address.toNat - base.toNat < 262144 := by
          rw [UInt64.lt_iff_toNat_lt, sub]; rfl
        rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr h)]
        by_cases i : address.toNat - base.toNat < 262144
        · simp only [ite_eq_left (lt.mpr i)]
          rw [ite_eq_right (fun e => by rw [← UInt64.toNat_inj, sub, big] at e; omega),
            ite_eq_left ⟨h, by omega⟩, sub]
        · simp only [ite_eq_right (fun x => i (lt.mp x))]
          rw [ite_eq_left trivial, ite_eq_right (fun x => i (by omega))]
      · rw [ite_eq_right h, ite_eq_left rfl]
        rw [UInt64.le_iff_toNat_le] at h
        rw [ite_eq_right (fun x => h x.1)]
  bounded _ _ := Nat.le_refl 0

/-! ## The heap of a region -/

open Cada.Core.Heap (Heap)
open Cada.Heap (Config Reply)

/-- Nothing of a region is set aside. -/
theorem ours_reserve {c : Config} (ours : Ours c) : c.reserve = [] := by
  refine List.flatMap_eq_nil_iff.mpr fun i hi => ?_
  have hi := List.mem_range.mp hi
  have : c.reserved i = 0 := by
    show (c.budget i + c.slots i - 1) / c.slots i = 0
    rw [ours.budgets i hi]
    generalize c.slots i = n
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · rfl
    · exact Nat.div_eq_of_lt (by omega)
  rw [this]; rfl

theorem ours_region {c : Config} (ours : Ours c) : c.region.Valid := by
  rw [ours.region]; decide

theorem ours_valid {c : Config} (ours : Ours c) : c.Valid := by
  refine ⟨ours_region ours, fun i hi => ?_⟩
  have hs : c.slots i = 4096 / (8 * (i + 1)) := by
    show 2 ^ c.slabOrder i / _ = _
    rw [ours.slabs i hi]; rfl
  have hi : i < 512 := hi
  rw [hs, ours.slabs i hi, ours.region]
  refine ⟨Nat.le_refl _, Nat.div_pos (by omega) (by omega), ?_⟩
  exact Nat.le_trans (Nat.div_le_self _ _) (by decide)

/-- A heap that is set up as `Ours` says begins. -/
theorem ours_begins {c : Config} (ours : Ours c) : ∃ b, Cada.Heap.start c = .ok b := by
  unfold Cada.Heap.start Cada.BlockTree.place Cada.BlockTree.start
  rw [ite_eq_left (ours_valid ours), ite_eq_left (ours_region ours), ours_reserve ours, List.mergeSort_nil]
  exact ⟨_, rfl⟩

/-- Starting a heap in words that are set up as `Ours` says, of which there are enough, gives the
heap that a region begins with. -/
theorem started {len : UInt64} (s : Cada.Core.Heap.Fresh len)
    (ours : Ours (Cada.Core.Heap.configIn 12 len s)) (room : Cada.Core.Heap.wordsOf s ≤ len.toNat) :
    (Cada.Core.Heap.start 12 len s).read 0 = 0 ∧ ∃ h : Heap,
      h.tree.mem = Cada.Core.Heap.start 12 len s ∧ ∃ b, Begun b ∧ h.Stands b := by
  rcases Cada.Core.Heap.start_eq 12 len s with ⟨z, h, e, b, begun, stands⟩ | ⟨-, no⟩ | ⟨-, no⟩ | ⟨-, no⟩
  · exact ⟨z, h, e, b, ⟨_, ours, begun⟩, stands⟩
  · exact absurd ⟨ours_valid ours, by rw [ours.region]; decide, by rw [ours.aligned]; decide⟩ no
  · omega
  · obtain ⟨b, e⟩ := ours_begins ours
    rw [e] at no; cases no

/-- The linked call that gives out a block does what `Region.give` says. -/
theorem gives {h : Heap} {r : Region} (stands : h.Stands r.heap) (bytes : UInt64) :
    let h' := Cada.Core.Heap.alloc h bytes 64
    match r.give bytes.toNat with
    | some (address, r') => h'.tree.mem.read 0 = 0 ∧
        address = r.base + (h'.tree.mem.read 2).toNat ∧ h'.Stands r'.heap
    | none => h'.tree.mem.read 0 ≠ 0 ∧ h'.Stands r.heap := by
  have e := Cada.Core.Heap.alloc_eq stands bytes 64
  unfold Region.give
  rw [show align = (64 : UInt64).toNat from rfl]
  revert e
  unfold Cada.Heap.exec Cada.Core.Heap.allocReply
  dsimp only
  cases Cada.Heap.alloc r.heap bytes.toNat (64 : UInt64).toNat with
  | ok x =>
    rintro ⟨e1, e2⟩
    split at e2
    next z =>
      have e2 := Reply.allocated.inj e2
      exact ⟨z, by rw [← e2], e1⟩
    next => cases e2
  | error why =>
    rintro ⟨e1, e2⟩
    split at e2
    next => cases e2
    next z => exact ⟨z, e1⟩

/-- The linked call that takes back a block does what `Region.back` says. -/
theorem takes_back {h : Heap} {r : Region} (stands : h.Stands r.heap) {address : Nat}
    {offset : UInt64} (o : offset.toNat = address - r.base) :
    let h' := Cada.Core.Heap.free h offset
    match r.back address with
    | some r' => h'.tree.mem.read 0 = 0 ∧ h'.Stands r'.heap
    | none => h'.tree.mem.read 0 ≠ 0 ∧ h'.Stands r.heap := by
  have e := Cada.Core.Heap.free_eq stands offset
  unfold Region.back
  rw [← o]
  revert e
  unfold Cada.Heap.exec Cada.Core.Heap.freeReply
  dsimp only
  cases Cada.Heap.free r.heap offset.toNat with
  | ok x =>
    rintro ⟨e1, e2⟩
    split at e2
    next z => exact ⟨z, e1⟩
    next => cases e2
  | error why =>
    rintro ⟨e1, e2⟩
    split at e2
    next => cases e2
    next z => exact ⟨z, e1⟩

end LeanBoot.Core.SmallBlocks

-- SPDX-License-Identifier: MIT
import LeanBoot.DeviceTree.Impl
import LeanBoot.DeviceTree.Refinement.Texts
import LeanBoot.Memory.Refinement

/-!
# Device tree reader: one node

What the core remembers of a node's properties, and that it reads the same meaning in
them as the specification does.
-/

-- A chain of stores is simplified by one list of rules, not all of use in each place.
set_option linter.unusedSimpArgs false

namespace LeanBoot.Core.DeviceTree

open LeanBoot.Spec.DeviceTree
open Mem (word put)

variable {n w : UInt64}

/-- What the reader has checked of a tree's header. -/
structure Fits (n : UInt64) (h : Header) : Prop where
  /-- The tree lies in the input. -/
  total : h.total ≤ n.toNat
  /-- It is no larger than Linux allows. -/
  small : h.total ≤ 2097152
  /-- The structure block does not start in the header. -/
  start : 40 ≤ h.structure_.start
  /-- The structure block is inside. -/
  inside : h.structure_.start + h.structure_.length ≤ h.total
  /-- The strings block is inside. -/
  strings : h.strings.start + h.strings.length ≤ h.total

/-! ## Values -/

/-- A word stands for the place of a value inside the tree, or for none. -/
def Packs (n x : UInt64) : Option Span → Prop
  | none => x = 0
  | some v => x.toNat = v.start * 4294967296 + v.length ∧ 0 < v.start ∧
      v.start + v.length ≤ n.toNat ∧ v.start + v.length ≤ 2097152

theorem Packs.start {x : UInt64} {v : Span} (h : Packs n x (some v)) :
    (start x).toNat = v.start := by
  have := h.1; have := h.2.2.2
  simp only [DeviceTree.start, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem Packs.length {x : UInt64} {v : Span} (h : Packs n x (some v)) :
    (length x).toNat = v.length := by
  have := h.1; have := h.2.2.2
  simp only [DeviceTree.length, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem Packs.ne_zero {x : UInt64} {v : Span} (h : Packs n x (some v)) : x ≠ 0 := by
  rintro rfl
  have h1 := h.1; have := h.2.1
  simp only [UInt64.toNat_ofNat, Nat.zero_mod] at h1
  omega

/-- The properties the reader knows, in the order of their words. -/
def names : List String :=
  ["#address-cells", "#size-cells", "compatible", "status", "reg", "device_type", "interrupts",
   "method", "memory-region", "phandle", "no-map", "dma-ranges", "interconnects",
   "interconnect-names"]

theorem names_apart : apart names = true := by decide

/-- Words 16 to 29 hold a node's known properties. -/
def Slots (t : Input n) (h : Header) (m : Mem w) (node : Node) : Prop :=
  ∀ k, ∀ hk : k < 14, Packs n (m.read (16 + k)) (node.value? t.view h (names[k]'hk))

theorem Slots.get {t : Input n} {h : Header} {m : Mem w} {node : Node} (s : Slots t h m node)
    (k : UInt64) (hk : k.toNat < 14) (hj : (16 + k).toNat < 32) :
    Packs n (value m k hj) (node.value? t.view h (names[k.toNat]'hk)) := by
  have e : (16 + k).toNat = 16 + k.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  rw [value, Mem.word_eq, e]; exact s k.toNat hk

theorem names_inj : ∀ a b : Fin 14, names[a.1]'a.2 = names[b.1]'b.2 → a = b := by decide

/-- A chain of tests of which at most one succeeds finds the one that does. -/
theorem chain_eq (b : Nat → Bool)
    (one : ∀ j k, j < 14 → k < 14 → b j = true → b k = true → j = k) (k : Nat) (hk : k < 14) :
    (if b 0 then 0 else if b 1 then 1 else if b 2 then 2 else if b 3 then 3 else if b 4 then 4
      else if b 5 then 5 else if b 6 then 6 else if b 7 then 7 else if b 8 then 8
      else if b 9 then 9 else if b 10 then 10 else if b 11 then 11 else if b 12 then 12
      else if b 13 then 13 else 14 : UInt64).toNat = k ↔ b k = true := by
  have pick : ∀ j, j < 14 → b j = true → (j = k ↔ b k = true) :=
    fun j hj h => ⟨fun e => e ▸ h, fun h' => one j k hj hk h h'⟩
  by_cases h0 : b 0 = true
  · rw [ite_eq_left h0]; exact pick 0 (by decide) h0
  rw [ite_eq_right h0]
  by_cases h1 : b 1 = true
  · rw [ite_eq_left h1]; exact pick 1 (by decide) h1
  rw [ite_eq_right h1]
  by_cases h2 : b 2 = true
  · rw [ite_eq_left h2]; exact pick 2 (by decide) h2
  rw [ite_eq_right h2]
  by_cases h3 : b 3 = true
  · rw [ite_eq_left h3]; exact pick 3 (by decide) h3
  rw [ite_eq_right h3]
  by_cases h4 : b 4 = true
  · rw [ite_eq_left h4]; exact pick 4 (by decide) h4
  rw [ite_eq_right h4]
  by_cases h5 : b 5 = true
  · rw [ite_eq_left h5]; exact pick 5 (by decide) h5
  rw [ite_eq_right h5]
  by_cases h6 : b 6 = true
  · rw [ite_eq_left h6]; exact pick 6 (by decide) h6
  rw [ite_eq_right h6]
  by_cases h7 : b 7 = true
  · rw [ite_eq_left h7]; exact pick 7 (by decide) h7
  rw [ite_eq_right h7]
  by_cases h8 : b 8 = true
  · rw [ite_eq_left h8]; exact pick 8 (by decide) h8
  rw [ite_eq_right h8]
  by_cases h9 : b 9 = true
  · rw [ite_eq_left h9]; exact pick 9 (by decide) h9
  rw [ite_eq_right h9]
  by_cases h10 : b 10 = true
  · rw [ite_eq_left h10]; exact pick 10 (by decide) h10
  rw [ite_eq_right h10]
  by_cases h11 : b 11 = true
  · rw [ite_eq_left h11]; exact pick 11 (by decide) h11
  rw [ite_eq_right h11]
  by_cases h12 : b 12 = true
  · rw [ite_eq_left h12]; exact pick 12 (by decide) h12
  rw [ite_eq_right h12]
  by_cases h13 : b 13 = true
  · rw [ite_eq_left h13]; exact pick 13 (by decide) h13
  rw [ite_eq_right h13]
  refine ⟨fun e => absurd e (Nat.ne_of_gt hk), fun h => ?_⟩
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
      k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    contradiction

theorem known_eq (t : Input n) (p len : UInt64) (hp : p.toNat + 32 < 2 ^ 64) (k : Nat)
    (hk : k < 14) : (known t p len).toNat = k ↔
      begins t.view (span p len) (names[k]'hk) = true := by
  have e : names[k]'hk = names.getD k "" := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have same : ∀ j, ∀ hj : j < 14, names.getD j "" = names[j]'hj := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [e]
  unfold known
  rw [begins_address_cells _ _ _ hp, begins_size_cells _ _ _ hp, begins_compatible _ _ _ hp,
    begins_status _ _ _ hp, begins_reg _ _ _ hp, begins_device_type _ _ _ hp,
    begins_interrupts _ _ _ hp, begins_method _ _ _ hp, begins_memory_region _ _ _ hp,
    begins_phandle _ _ _ hp, begins_no_map _ _ _ hp, begins_dma_ranges _ _ _ hp,
    begins_interconnects _ _ _ hp, begins_interconnect_names _ _ _ hp]
  refine chain_eq (fun k => begins t.view (span p len) (names.getD k "")) ?_ k hk
  intro i j hi hj h h'
  simp only [same i hi, same j hj] at h h'
  exact congrArg Fin.val (names_inj ⟨i, hi⟩ ⟨j, hj⟩
    (begins_one names_apart (List.getElem_mem hi) (List.getElem_mem hj) h h'))

end LeanBoot.Core.DeviceTree

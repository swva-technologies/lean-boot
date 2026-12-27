-- SPDX-License-Identifier: MIT
import LeanBoot.DeviceTree.Refinement.Node
import LeanBoot.DeviceTree.Refinement.Words

/-!
# Device tree reader: what properties say

Numbers, cells, interrupts and the known texts of `compatible`, read by the core as the
specification reads them.
-/

-- A chain of stores is simplified by one list of rules, not all of use in each place.
set_option linter.unusedSimpArgs false

namespace LeanBoot.Core.DeviceTree

open LeanBoot.Spec.DeviceTree
open Mem (word put)

variable {n w : UInt64} {t : Input n} {h : Header} {m : Mem w} {node : Node}

/-- A word stands for a number, or for a property that is not one. -/
def Reads (x : UInt64) : Option Nat → Prop
  | none => x = 4294967296
  | some z => x.toNat = z ∧ z < 4294967296

theorem number_eq {x absent : UInt64} {text : String}
    (hv : Packs n x (node.value? t.view h text)) (ha : absent.toNat < 4294967296) :
    Reads (number t x absent) (node.number? t.view h text absent.toNat) := by
  unfold Node.number? number
  generalize node.value? t.view h text = v at hv
  match v with
  | none =>
    obtain rfl : x = 0 := hv
    exact ⟨rfl, ha⟩
  | some v =>
    have hl := hv.length
    have hs := hv.start
    have hi := hv.2.2.1
    rw [ite_eq_right hv.ne_zero]
    by_cases c : v.length = 4
    · have c' : length x = 4 := UInt64.toNat_inj.mp (hl.trans c)
      rw [ite_eq_left c']
      simp only [c, ite_true]
      exact ⟨by rw [cell_eq t _ (by omega), hs], big4_lt _ _⟩
    · have c' : length x ≠ 4 := fun e => c (by rw [← hl, e]; rfl)
      rw [ite_eq_right c']
      simp only [c, ite_false]
      rfl

/-- A word stands for the cells of a node's children, or for cells that are of no use. -/
def Cells (x : UInt64) : Option (Nat × Nat) → Prop
  | none => x = 0
  | some (a, s) => x.toNat = a * 4 + s ∧ (a = 1 ∨ a = 2) ∧ (s = 1 ∨ s = 2)

theorem Reads.eq_iff {x : UInt64} {v : Option Nat} (hr : Reads x v) (k : UInt64)
    (hk : k.toNat < 4294967296) : x = k ↔ v = some k.toNat := by
  match v with
  | none =>
    obtain rfl : x = 4294967296 := hr
    refine ⟨fun e => ?_, fun e => by cases e⟩
    rw [← e] at hk; exact absurd hk (by decide)
  | some z =>
    rw [← UInt64.toNat_inj, hr.1]; simp

theorem cells_eq (s : Slots t h m node) : Cells (cells t m) (node.cells? t.view h) := by
  have ha := number_eq (text := "#address-cells") (s.get 0 (by decide) (by decide))
    (absent := 2) (by decide)
  have hs := number_eq (text := "#size-cells") (s.get 1 (by decide) (by decide))
    (absent := 1) (by decide)
  unfold cells Node.cells?
  simp only [ha.eq_iff 1 (by decide), ha.eq_iff 2 (by decide), hs.eq_iff 1 (by decide),
    hs.eq_iff 2 (by decide)]
  generalize ea : node.number? t.view h "#address-cells" (UInt64.toNat 2) = a at *
  generalize es : node.number? t.view h "#size-cells" (UInt64.toNat 1) = z at *
  have ea' : node.number? t.view h "#address-cells" 2 = a := ea
  have es' : node.number? t.view h "#size-cells" 1 = z := es
  rw [ea', es']
  match a, z with
  | none, _ => simp [Cells]
  | some a, none => simp [Cells]
  | some a, some z =>
    simp only [Option.some.injEq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    split
    next c =>
      refine ⟨?_, c⟩
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod, ha.1, hs.1]
      omega
    next => rfl

theorem inUse_eq (s : Slots t h m node) : inUse t m = node.inUse t.view h := by
  have hv := s.get 3 (by decide) (by decide)
  unfold inUse Node.inUse
  generalize value m 3 _ = x at hv
  have hv' : Packs n x (node.value? t.view h "status") := hv
  generalize node.value? t.view h "status" = v at hv'
  match v with
  | none => obtain rfl : x = 0 := hv'; rfl
  | some v =>
    have hp : (start x).toNat + 32 < 2 ^ 64 := by
      have := hv'.2.2.2; rw [hv'.start]; omega
    have e : span (start x) (length x) = v := by rw [span, hv'.start, hv'.length]
    have ne : (x == 0) = false := by simp [hv'.ne_zero]
    simp only [is_okay _ _ _ hp, is_ok _ _ _ hp, e, ne, Bool.false_or]

theorem edge_eq (x : UInt64) :
    (if x % 4 = 0 then 0 else 1 : UInt64).toNat = (decide (x.toNat % 4 ≠ 0)).toNat := by
  have : x % 4 = 0 ↔ x.toNat % 4 = 0 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod]; simp
  by_cases c : x % 4 = 0
  · rw [ite_eq_left c]; simp [this.mp c]
  · rw [ite_eq_right c, decide_eq_true (p := x.toNat % 4 ≠ 0) fun e => c (this.mpr e)]; rfl

/-- A word stands for an interrupt, or for none that makes sense. -/
def Interrupts (x : UInt64) : Option (Nat × Bool) → Prop
  | none => x = 0
  | some (i, edge) => x.toNat = i * 2 + edge.toNat ∧ 0 < i ∧ i < 1024

theorem interrupt_eq (s : Slots t h m node) (i : UInt64) (hi : i.toNat < 4) :
    Interrupts (interrupt t m i) (node.interrupt? t.view h i.toNat) := by
  have hv := s.get 6 (by decide) (by decide)
  unfold interrupt Node.interrupt?
  generalize value m 6 _ = x at hv
  have hv' : Packs n x (node.value? t.view h "interrupts") := hv
  generalize node.value? t.view h "interrupts" = v at hv'
  have e12 : (12 * i + 12).toNat = 12 * i.toNat + 12 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    omega
  match v with
  | none => obtain rfl : x = 0 := hv'; rfl
  | some v =>
    have hl := hv'.length
    have hs := hv'.start
    have h1 := hv'.2.2.1
    have h2 := hv'.2.2.2
    have lt : length x < 12 * i + 12 ↔ v.length < 12 * i.toNat + 12 := by
      rw [UInt64.lt_iff_toNat_lt, hl, e12]
    simp only [hv'.ne_zero, false_or, lt]
    by_cases c : v.length < 12 * i.toNat + 12
    · rw [ite_eq_left c, ite_eq_left c]; rfl
    rw [ite_eq_right c, ite_eq_right c]
    have ep : (start x + 12 * i).toNat = v.start + 12 * i.toNat := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod, hs]
      omega
    generalize start x + 12 * i = p at ep
    have e4 : (p + 4).toNat = v.start + 12 * i.toNat + 4 := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, ep]
      omega
    have e8 : (p + 8).toNat = v.start + 12 * i.toNat + 8 := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, ep]
      omega
    have c0 := cell_eq t p (by omega)
    have c4 := cell_eq t (p + 4) (by omega)
    have c8 := cell_eq t (p + 8) (by omega)
    rw [ep] at c0; rw [e4] at c4; rw [e8] at c8
    have he := edge_eq (t.cell (p + 8))
    rw [c8] at he
    simp only [← UInt64.toNat_inj (a := t.cell p), UInt64.lt_iff_toNat_lt, c0, c4]
    have hb := Bool.toNat_le (decide (t.view.big (v.start + 12 * i.toNat + 8) 4 % 4 ≠ 0))
    generalize (if t.cell (p + 8) % 4 = 0 then 0 else 1 : UInt64) = edge at *
    generalize t.cell (p + 4) = number at *
    generalize t.view.big (v.start + 12 * i.toNat + 4) 4 = N at *
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    split
    next c =>
      refine ⟨?_, by omega, by omega⟩
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod, c4, he]
      omega
    next =>
      split
      next c =>
        refine ⟨?_, by omega, by omega⟩
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
          Nat.reduceMod, c4, he]
        omega
      next => rfl

/-! ## Known texts -/

/-- The core's number for a kind, or 0 for none. -/
def codeOf : Option Kind → Nat
  | none => 0
  | some k => code k

theorem code_pos (k : Kind) : 0 < code k := by cases k <;> decide

/-- What a list of known texts says of a place. -/
def look (b : Bytes) (s : Span) (known : List (String × Kind)) : Option Kind :=
  known.findSome? fun (text, kind) => if begins b s text then some kind else none

theorem device_eq (p len : UInt64) (hp : p.toNat + 32 < 2 ^ 64) :
    (device t p len).toNat = codeOf (look t.view (span p len) devices) := by
  unfold device look devices
  rw [begins_virtio_mmio _ _ _ hp, begins_arm_pl011 _ _ _ hp, begins_arm_pl031 _ _ _ hp,
    begins_arm_psci_1_0 _ _ _ hp, begins_arm_armv8_timer _ _ _ hp,
    begins_arm_cortex_a15_gic _ _ _ hp, begins_arm_gic_400 _ _ _ hp]
  simp only [List.findSome?_cons, List.findSome?_nil]
  cases begins t.view (span p len) "virtio,mmio"
  case true => rfl
  cases begins t.view (span p len) "arm,pl011"
  case true => rfl
  cases begins t.view (span p len) "arm,pl031"
  case true => rfl
  cases begins t.view (span p len) "arm,psci-1.0"
  case true => rfl
  cases begins t.view (span p len) "arm,armv8-timer"
  case true => rfl
  cases begins t.view (span p len) "arm,cortex-a15-gic"
  case true => rfl
  cases begins t.view (span p len) "arm,gic-400"
  case true => rfl
  rfl

theorem poolKind_eq (p len : UInt64) (hp : p.toNat + 32 < 2 ^ 64) :
    (poolKind t p len).toNat =
      codeOf (look t.view (span p len) [("restricted-dma-pool", .pool)]) := by
  unfold poolKind look
  rw [begins_restricted_dma_pool _ _ _ hp]
  simp only [List.findSome?_cons, List.findSome?_nil]
  cases begins t.view (span p len) "restricted-dma-pool" <;> rfl

/-- A step that leaves the findings alone: the words it changed and its rounds. -/
structure Quiet (changed : List Nat) (m m' : Mem w) (rounds : Nat) : Prop where
  /-- No other of the first words changed. -/
  keeps : Keeps changed m m'
  /-- The findings are as they were. -/
  holds : ∀ found, Holds m found → Holds m' found
  /-- The rounds its loops made. -/
  rounds : m'.rounds ≤ m.rounds + rounds

theorem Quiet.refl (l : List Nat) (m : Mem w) : Quiet l m m 0 :=
  ⟨Keeps.refl _ _, fun _ h => h, Nat.le_refl _⟩

theorem Quiet.put {l : List Nat} {a b : Mem w} {r : Nat} (q : Quiet l a b r) (i v : UInt64)
    (hi : i.toNat < 32) (hl : i.toNat ∈ l) (h1 : i.toNat ≠ 1) : Quiet l a (b.put i v hi) r :=
  ⟨q.keeps.put i v hi hl, fun _ h => (q.holds _ h).put i v hi h1, q.rounds⟩

theorem Quiet.tick {l : List Nat} {a b : Mem w} {r : Nat} (q : Quiet l a b r) :
    Quiet l a b.tick (r + 1) :=
  ⟨q.keeps, fun _ h => (q.holds _ h).tick, by
    have := q.rounds
    simp only [Mem.rounds_tick]; omega⟩

theorem Quiet.mono {l l' : List Nat} {a b : Mem w} {r r' : Nat} (q : Quiet l a b r)
    (hl : l ⊆ l') (hr : r ≤ r') : Quiet l' a b r' :=
  ⟨q.keeps.mono hl, q.holds, Nat.le_trans q.rounds (Nat.add_le_add_left hr _)⟩

theorem Quiet.then {l : List Nat} {a b c : Mem w} {ans : Answer} {r r' : Nat}
    (q : Quiet l a b r) (d : Did l b c ans r') : Did l a c ans (r + r') :=
  ⟨d.shows_, q.keeps.trans d.keeps, by have := q.rounds; have := d.rounds; omega⟩

/-- The first number of a range that something is known of. -/
theorem findSome_range {α : Type} {f : Nat → Option α} {k : Nat} {y : α} :
    ∀ {len : Nat}, k < len → (∀ i < k, f i = none) → f k = some y →
      (List.range len).findSome? f = some y := by
  intro len hk h0 h1
  rw [List.findSome?_eq_some_iff]
  refine ⟨List.range k, k, (List.range (len - (k + 1))).map (k + 1 + ·), ?_, h1, ?_⟩
  · rw [show len = k + 1 + (len - (k + 1)) by omega, List.range_add, List.range_succ]
    simp
  · intro i hi; exact h0 i (List.mem_range.mp hi)

theorem firstKnown_eq (s : Slots t h m node) {kind : UInt64 → UInt64 → UInt64}
    {known : List (String × Kind)}
    (hk : ∀ p len : UInt64, p.toNat + 32 < 2 ^ 64 →
      (kind p len).toNat = codeOf (look t.view (span p len) known)) {most : Nat}
    (hm : ∀ v, node.value? t.view h "compatible" = some v → v.length ≤ most) :
    Quiet [13] m (firstKnown t m kind) most ∧
      ((firstKnown t m kind).read 13).toNat = codeOf
        ((node.value? t.view h "compatible").bind (Spec.DeviceTree.firstKnown t.view · known)) := by
  have hv := s.get 2 (by decide) (by decide)
  unfold firstKnown
  generalize value m 2 _ = x at hv
  have hv' : Packs n x (node.value? t.view h "compatible") := hv
  generalize node.value? t.view h "compatible" = v at hv' hm
  have q0 : Quiet [13] m (put m 13 0) 0 := (Quiet.refl _ m).put _ _ _ (by simp) (by simp)
  match v with
  | none =>
    obtain rfl : x = 0 := hv'
    have : length 0 = 0 := rfl
    dsimp only
    rw [this, loop, dite_eq_left rfl]
    exact ⟨q0.mono (List.Subset.refl _) (Nat.zero_le _), by simp [codeOf]⟩
  | some v =>
    have hl := hv'.length
    have hs := hv'.start
    have h0 := hv'.2.1
    have h2 := hv'.2.2.2
    have hm := hm v rfl
    let f : Nat → Option Kind := fun i =>
      if i = 0 ∨ t.view.byte (v.start + i - 1) = 0 then
        look t.view ⟨v.start + i, v.length - i⟩ known else none
    have goal : (some v).bind (Spec.DeviceTree.firstKnown t.view · known) =
        (List.range v.length).findSome? f := rfl
    rw [goal]
    refine loop_rule
      (P := fun left i m' => i.toNat + left = v.length ∧ (∀ j < i.toNat, f j = none) ∧
        Quiet [13] m m' i.toNat ∧ m'.read 13 = 0)
      (Q := fun m' => Quiet [13] m m' most ∧
        (m'.read 13).toNat = codeOf ((List.range v.length).findSome? f)) ?_ ?_ ?_
    · rintro left i m' ⟨e, hf, q, hz⟩
      have ei : (i + 1).toNat = i.toNat + 1 := by
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
      have ep : (start x + i).toNat = v.start + i.toNat := by
        simp only [UInt64.toNat_add, hs]; omega
      have ep1 : (start x + i - 1).toNat = v.start + i.toNat - 1 := by
        rw [UInt64.toNat_sub, ep]; simp only [UInt64.toNat_ofNat]; omega
      have el : (length x - i).toNat = v.length - i.toNat := by
        rw [UInt64.toNat_sub, hl]; omega
      have cond : (i = 0 ∨ t.at (start x + i - 1) = 0) ↔
          (i.toNat = 0 ∨ t.view.byte (v.start + i.toNat - 1) = 0) := by
        rw [at_zero, ep1, ← UInt64.toNat_inj]; rfl
      have next : f i.toNat = none → (i + 1).toNat + left = v.length ∧
          (∀ j < (i + 1).toNat, f j = none) ∧ Quiet [13] m m'.tick (i + 1).toNat ∧
          m'.tick.read 13 = 0 := by
        intro hn
        refine ⟨by omega, fun j hj => ?_, by rw [ei]; exact q.tick, hz⟩
        rcases Nat.lt_or_ge j i.toNat with c | c
        · exact hf j c
        · obtain rfl : j = i.toNat := by omega
          exact hn
      have hk := hk (start x + i) (length x - i) (by omega)
      have es : span (start x + i) (length x - i) = ⟨v.start + i.toNat, v.length - i.toNat⟩ := by
        rw [span, ep, el]
      rw [es] at hk
      simp only [cond]
      by_cases c : i.toNat = 0 ∨ t.view.byte (v.start + i.toNat - 1) = 0
      · have fe : f i.toNat = look t.view ⟨v.start + i.toNat, v.length - i.toNat⟩ known := ite_eq_left c
        rw [← fe] at hk
        simp only [ite_eq_left c]
        cases ef : f i.toNat with
        | none =>
          have : kind (start x + i) (length x - i) = 0 := by
            rw [ef] at hk; exact UInt64.toNat_inj.mp hk
          simp only [this, ite_true]
          exact next ef
        | some y =>
          rw [ef] at hk
          have : kind (start x + i) (length x - i) ≠ 0 := by
            intro e0; rw [e0] at hk
            have := code_pos y
            simp only [codeOf, UInt64.toNat_ofNat, Nat.zero_mod] at hk; omega
          simp only [this, ite_false]
          refine ⟨((q.tick).put _ _ _ (by simp) (by simp)).mono (List.Subset.refl _) (by omega), ?_⟩
          rw [findSome_range (by omega) hf ef]
          simp [hk]
      · have fe : f i.toNat = none := ite_eq_right c
        simp only [ite_eq_right c]
        exact next fe
    · rintro i m' ⟨e, hf, q, hz⟩
      refine ⟨q.mono (List.Subset.refl _) (by omega), ?_⟩
      have : (List.range v.length).findSome? f = none := by
        rw [List.findSome?_eq_none_iff]
        intro j hj; exact hf j (by have := List.mem_range.mp hj; omega)
      rw [this, hz]; rfl
    · exact ⟨by simp [hl], by simp, by simpa using q0, by simp⟩

end LeanBoot.Core.DeviceTree

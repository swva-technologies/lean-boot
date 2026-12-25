-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.DeviceTree.Ranges

/-!
# Device tree reader: from a node to findings

What the core adds for a child of the root and for a child of `/reserved-memory` is what
the specification adds.
-/

-- A chain of stores is simplified by one list of rules, not all of use in each place.
set_option linter.unusedSimpArgs false

namespace LeanBoot.Core.DeviceTree

open LeanBoot.Spec.DeviceTree
open Mem (word put)

variable {n w : UInt64} {t : Input n} {h : Header} {m : Mem w} {node : Node}

/-- What the core knows of the innermost node once its properties are over. -/
structure Known (t : Input n) (h : Header) (m : Mem w) (node : Node) (most : Nat) : Prop where
  /-- Its properties. -/
  slots : Slots t h m node
  /-- Where its name starts. -/
  start : (m.read 4).toNat = node.name.start
  /-- How long its name is. -/
  length : (m.read 5).toNat = node.name.length
  /-- It lies in a tree. -/
  small : node.name.start + node.name.length < 4294967296
  /-- No value is longer than this. -/
  short : ∀ text v, node.value? t.view h text = some v → v.length ≤ most

theorem Known.keeps {l : List Nat} {m' : Mem w} {most : Nat} (k : Known t h m node most)
    (hk : Keeps l m m') (hl : ∀ j ∈ l, 9 ≤ j ∧ j < 16 ∨ j < 4) : Known t h m' node most where
  slots j hj := by
    rw [hk (16 + j) (by omega) fun x => by have := hl _ x; omega]; exact k.slots j hj
  start := by rw [hk 4 (by omega) fun x => by have := hl _ x; omega]; exact k.start
  length := by rw [hk 5 (by omega) fun x => by have := hl _ x; omega]; exact k.length
  small := k.small
  short := k.short

theorem finding_quiet (m : Mem w) (a b c d : UInt64) :
    Quiet [9, 10, 11, 12] m (finding m a b c d) 0 :=
  ((((Quiet.refl _ m).put _ _ _ (by simp) (by simp)).put _ _ _ (by simp) (by simp)).put _ _ _
    (by simp) (by simp)).put _ _ _ (by simp) (by simp)

theorem finding_making {most : Nat} (k : Known t h m node most) {a b c d : UInt64} {f : Finding}
    (ha : a.toNat = code f.kind) (hn : f.name = node.name) (hb : b.toNat = f.interrupt)
    (hc : c.toNat = f.flag.toNat) (hd : d.toNat = f.link) : Making (finding m a b c d) f := by
  constructor <;> simp [finding, ha, hb, hc, hd, hn, k.start, k.length]

/-- Starting a finding and adding it for each range. -/
theorem finding_placed {most : Nat} {found : List Finding} (k : Known t h m node most)
    (hh : Holds m found) (h0 : m.read 0 = 1) {a b c d x : UInt64} {f : Finding}
    (ha : a.toNat = code f.kind) (hn : f.name = node.name) (hb : b.toNat = f.interrupt)
    (hc : c.toNat = f.flag.toNat) (hd : d.toNat = f.link) {cells : Option (Nat × Nat)}
    (hx : Cells x cells) :
    Did [0, 1, 9, 10, 11, 12, 13] m (placed t (finding m a b c d) x)
      (node.placed t.view h cells (roomIn w) f found) (most + 1) := by
  have q := finding_quiet m a b c d
  have d' := placed_did (k.keeps q.keeps (by decide)).slots (q.holds _ hh)
    (finding_making k ha hn hb hc hd) (by simpa [finding] using h0) hx (k.short "reg")
  exact ((q.mono (l' := [0, 1, 9, 10, 11, 12, 13]) (by simp) (Nat.le_refl _)).then
    (d'.mono (by simp) (Nat.le_refl _))).mono (List.Subset.refl _) (by omega)

/-- Starting a finding and adding it without a range. -/
theorem finding_append {most : Nat} {found : List Finding} (k : Known t h m node most)
    (hh : Holds m found) {a b c d : UInt64} {f : Finding}
    (ha : a.toNat = code f.kind) (hn : f.name = node.name) (hb : b.toNat = f.interrupt)
    (hc : c.toNat = f.flag.toNat) (hd : d.toNat = f.link) (hr : f.range = ⟨0, 0⟩) :
    Did [0, 1, 9, 10, 11, 12, 13] m (append (finding m a b c d) 0 0)
      (add (roomIn w) found f) (most + 1) := by
  have q := finding_quiet m a b c d
  have d' := append_did (q.holds _ hh) (finding_making k ha hn hb hc hd) 0 0
  have e : { f with range := ⟨(0 : UInt64).toNat, (0 : UInt64).toNat⟩ } = f := by
    cases f; simp only at hr; subst hr; rfl
  rw [e] at d'
  exact ((q.mono (l' := [0, 1, 9, 10, 11, 12, 13]) (by simp) (Nat.le_refl _)).then
    (d'.mono (by simp) (Nat.le_refl _))).mono (List.Subset.refl _) (by omega)

/-- Doing nothing, and saying that it is done. -/
theorem nothing_did {found : List Finding} (hh : Holds m found) (r : Nat) (l : List Nat)
    (hl : 0 ∈ l) : Did l m (put m 0 0) (.ok found) r :=
  ⟨⟨by simp, hh.put _ _ _ (by simp)⟩, (Keeps.refl _ m).put _ _ _ hl, by simp⟩

/-- Doing nothing, while the status says malformed. -/
theorem malformed_did (h0 : m.read 0 = 1) (r : Nat) (l : List Nat) :
    Did l m m (.error .malformed) r := ⟨h0, Keeps.refl _ m, by omega⟩

/-- A comparison of a whole value, in the core's words and in the specification's. -/
theorem value_span {x : UInt64} {v : Span} (hv : Packs n x (some v)) :
    span (start x) (length x) = v ∧ (start x).toNat + 32 < 2 ^ 64 := by
  have := hv.2.2.2
  exact ⟨by rw [span, hv.start, hv.length], by rw [hv.start]; omega⟩

theorem halves {i : UInt64} {a : Nat} {b : Bool} (e : i.toNat = a * 2 + b.toNat) :
    (i / 2).toNat = a ∧ (i % 2).toNat = b.toNat := by
  have := Bool.toNat_le b
  simp only [UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem describe_did {most : Nat} {found : List Finding} (k : Known t h m node most)
    (hh : Holds m found) (h0 : m.read 0 = 1) {cells : Option (Nat × Nat)}
    (hc : Cells (m.read 6) cells) :
    Did [0, 1, 9, 10, 11, 12, 13] m (describe t m)
      (node.describe t.view h cells (roomIn w) found) (2 * most + 1) := by
  unfold describe Node.describe
  rw [inUse_eq k.slots]
  cases node.inUse t.view h
  case false => exact nothing_did hh _ _ (by simp)
  simp only [ite_true, Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have hv := k.slots.get 5 (by decide) (by decide)
  generalize value m 5 _ = x at hv
  have hv' : Packs n x (node.value? t.view h "device_type") := hv
  have mem : (x != 0 && is% t (start x) (length x) "memory") =
      (node.value? t.view h "device_type").any (is t.view · "memory") := by
    generalize node.value? t.view h "device_type" = v at hv'
    match v with
    | none => obtain rfl : x = 0 := hv'; rfl
    | some v =>
      have e := value_span hv'
      rw [is_memory _ _ _ e.2, e.1]; simp [hv'.ne_zero]
  unfold Node.device?
  rw [mem]
  cases (node.value? t.view h "device_type").any (is t.view · "memory")
  case true =>
    simp only [ite_true]
    exact (finding_placed k hh h0 (f := { kind := .memory, name := node.name }) rfl rfl rfl rfl rfl
      hc).mono (List.Subset.refl _) (by omega)
  obtain ⟨q, hk⟩ := firstKnown_eq k.slots (kind := device t) (known := devices) device_eq
    (k.short "compatible")
  simp only [Bool.false_eq_true, ite_false]
  generalize Option.bind (node.value? t.view h "compatible") _ = o at hk
  generalize firstKnown t m (device t) = m1 at *
  have q' := q.mono (l' := [0, 1, 9, 10, 11, 12, 13]) (by simp) (Nat.le_refl _)
  have k1 := k.keeps q.keeps (by decide)
  have hh1 := q.holds _ hh
  have h01 : m1.read 0 = 1 := by rw [q.keeps 0 (by decide) (by decide)]; exact h0
  have hc1 : Cells (m1.read 6) cells := by rw [q.keeps 6 (by decide) (by decide)]; exact hc
  clear q k hh h0 hc
  suffices d : Did [0, 1, 9, 10, 11, 12, 13] m1 _ _ (most + 1) from
    (q'.then d).mono (List.Subset.refl _) (by omega)
  clear q' mem hv hv'
  obtain hk : m1.read 13 = UInt64.ofNat (codeOf o) := by
    apply UInt64.toNat_inj.mp; rw [hk]
    rcases o with _ | o
    · rfl
    · cases o <;> rfl
  simp only [hk]
  have plain : ∀ kind : Kind, Did [0, 1, 9, 10, 11, 12, 13] m1
      (placed t (finding m1 (UInt64.ofNat (code kind)) 0 0 0) (m1.read 6))
      (node.placed t.view h cells (roomIn w) { kind := kind, name := node.name } found)
      (most + 1) := fun kind =>
    finding_placed k1 hh1 h01 (f := { kind := kind, name := node.name })
      (by cases kind <;> rfl) rfl rfl rfl rfl hc1
  rcases o with _ | o
  · exact nothing_did hh1 _ _ (by simp)
  cases o
  case memory => exact plain .memory
  case reserved => exact plain .reserved
  case unmapped => exact plain .unmapped
  case pool => exact plain .pool
  case distributor => exact plain .distributor
  case cpuInterface => exact plain .cpuInterface
  case uart => exact plain .uart
  case clock => exact plain .clock
  case timer =>
    have hi := interrupt_eq k1.slots 2 (by decide)
    have hi' : Interrupts (interrupt t m1 2) (node.interrupt? t.view h 2) := hi
    show Did _ _ (if interrupt t m1 2 = 0 then m1 else _) _ _
    simp only
    generalize node.interrupt? t.view h 2 = i at hi'
    generalize interrupt t m1 2 = x at hi'
    match i with
    | none => obtain rfl : x = 0 := hi'; exact malformed_did h01 _ _
    | some (i, edge) =>
      have ne : x ≠ 0 := by
        rintro rfl; have h1 := hi'.1; have h2 := hi'.2.1; simp at h1; omega
      have hx := halves hi'.1
      rw [ite_eq_right ne]
      exact finding_append k1 hh1 rfl rfl hx.1 hx.2 rfl rfl
  case psci =>
    have hv := k1.slots.get 7 (by decide) (by decide)
    show Did _ _ (if is% t (start (value m1 7)) (length (value m1 7)) "hvc" then _ else
      if is% t (start (value m1 7)) (length (value m1 7)) "smc" then _ else _) _ _
    generalize value m1 7 _ = x at hv
    have hv' : Packs n x (node.value? t.view h "method") := hv
    simp only
    generalize node.value? t.view h "method" = v at hv'
    match v with
    | none =>
      obtain rfl : x = 0 := hv'
      exact malformed_did h01 _ _
    | some v =>
      have e := value_span hv'
      rw [is_hvc _ _ _ e.2, is_smc _ _ _ e.2, e.1]
      simp only
      cases is t.view v "hvc"
      · cases is t.view v "smc"
        · exact malformed_did h01 _ _
        · exact finding_append k1 hh1 rfl rfl rfl rfl rfl rfl
      · exact finding_append k1 hh1 rfl rfl rfl rfl rfl rfl
  case virtio =>
    have hi : Interrupts (interrupt t m1 0) (node.interrupt? t.view h 0) :=
      interrupt_eq k1.slots 0 (by decide)
    have hp : Reads (number t (value m1 8) 0) (node.number? t.view h "memory-region" 0) :=
      number_eq (text := "memory-region") (k1.slots.get 8 (by decide) (by decide)) (by decide)
    show Did _ _ (if interrupt t m1 0 = 0 ∨ number t (value m1 8) 0 = 4294967296 then m1 else
      placed t (finding m1 9 (interrupt t m1 0 / 2) (interrupt t m1 0 % 2)
        (number t (value m1 8) 0)) (m1.read 6)) _ _
    simp only
    generalize node.interrupt? t.view h 0 = i at hi
    generalize interrupt t m1 0 = x at hi
    generalize node.number? t.view h "memory-region" 0 = r at hp
    generalize number t (value m1 8) 0 = y at hp
    match i, r with
    | none, _ => obtain rfl : x = 0 := hi; exact malformed_did h01 _ _
    | some (i, edge), none =>
      obtain rfl : y = 4294967296 := hp
      rw [ite_eq_left (Or.inr rfl)]; exact malformed_did h01 _ _
    | some (i, edge), some r =>
      have ne : ¬ (x = 0 ∨ y = 4294967296) := by
        rintro (rfl | rfl)
        · have h1 := hi.1; have h2 := hi.2.1; simp at h1; omega
        · have h1 := hp.1; have h2 := hp.2; simp at h1; omega
      have hx := halves hi.1
      rw [ite_eq_right ne]
      exact finding_placed k1 hh1 h01 rfl rfl hx.1 hx.2 hp.1 hc1

theorem reserve_did {most : Nat} {found : List Finding} (k : Known t h m node most)
    (hh : Holds m found) (h0 : m.read 0 = 1) {cells : Option (Nat × Nat)}
    (hc : Cells (m.read 7) cells) :
    Did [0, 1, 9, 10, 11, 12, 13] m (reserve t m)
      (node.reserve t.view h cells (roomIn w) found) (2 * most + 1) := by
  unfold reserve Node.reserve
  rw [inUse_eq k.slots]
  cases node.inUse t.view h
  case false => exact nothing_did hh _ _ (by simp)
  have hp : Reads (number t (value m 9) 0) (node.number? t.view h "phandle" 0) :=
    number_eq (text := "phandle") (k.slots.get 9 (by decide) (by decide)) (by decide)
  simp only [ite_true, Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  generalize node.number? t.view h "phandle" 0 = r at hp
  generalize number t (value m 9) 0 = y at hp
  match r with
  | none =>
    obtain rfl : y = 4294967296 := hp
    exact malformed_did h0 _ _
  | some r =>
    have ne : y ≠ 4294967296 := by
      rintro rfl; have h1 := hp.1; have h2 := hp.2; simp at h1; omega
    simp only [ite_eq_right ne]
    have hv : Packs n (value m 10) (node.value? t.view h "no-map") :=
      k.slots.get 10 (by decide) (by decide)
    unfold Node.reservation
    generalize node.value? t.view h "no-map" = v at hv
    generalize value m 10 _ = x at hv
    match v with
    | some v =>
      rw [ite_eq_right hv.ne_zero]
      exact (finding_placed k hh h0 rfl rfl rfl rfl hp.1 hc).mono (List.Subset.refl _) (by omega)
    | none =>
      obtain rfl : x = 0 := hv
      obtain ⟨q, hk⟩ := firstKnown_eq k.slots (kind := poolKind t)
        (known := [("restricted-dma-pool", .pool)]) poolKind_eq (k.short "compatible")
      simp only [ite_true, Option.isSome_none, Bool.false_eq_true, ite_false]
      generalize Option.bind (node.value? t.view h "compatible") _ = o at hk
      generalize firstKnown t m (poolKind t) = m1 at *
      have q' := q.mono (l' := [0, 1, 9, 10, 11, 12, 13]) (by simp) (Nat.le_refl _)
      have k1 := k.keeps q.keeps (by decide)
      have h01 : m1.read 0 = 1 := by rw [q.keeps 0 (by decide) (by decide)]; exact h0
      refine (q'.then (finding_placed k1 (q.holds _ hh) h01 ?_ rfl rfl rfl hp.1 hc)).mono
        (List.Subset.refl _) (by omega)
      rcases o with _ | o
      · have : m1.read 13 = 0 := UInt64.toNat_inj.mp hk
        rw [ite_eq_left this]; rfl
      · have : m1.read 13 ≠ 0 := by
          intro e; rw [e] at hk
          have := code_pos o
          simp [codeOf] at hk; omega
        rw [ite_eq_right this]; rfl

end LeanBoot.Core.DeviceTree

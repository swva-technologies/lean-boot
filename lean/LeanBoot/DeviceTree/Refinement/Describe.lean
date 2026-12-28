-- SPDX-License-Identifier: MIT
import LeanBoot.DeviceTree.Refinement.Ranges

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

/-- The core sees a range of RAM as the specification does. -/
theorem device_type_memory (s : Slots t h m node) :
    (value m 5 != 0 && is% t (start (value m 5)) (length (value m 5)) "memory") =
      (node.value? t.view h "device_type").any (is t.view · "memory") := by
  have hv : Packs n (value m 5) (node.value? t.view h "device_type") :=
    s.get 5 (by decide) (by decide)
  generalize value m 5 _ = x at hv
  generalize node.value? t.view h "device_type" = v at hv
  match v with
  | none => obtain rfl : x = 0 := hv; rfl
  | some v =>
    have e := value_span hv
    rw [is_memory _ _ _ e.2, e.1]; simp [hv.ne_zero]

/-- And a reserved node. -/
theorem isKept_eq (s : Slots t h m node) : isKept t m = node.isKept t.view h := by
  have hv : Packs n (value m 3) (node.value? t.view h "status") :=
    s.get 3 (by decide) (by decide)
  unfold isKept Node.isKept
  dsimp only
  generalize value m 3 _ = x at hv
  generalize node.value? t.view h "status" = v at hv
  match v with
  | none => obtain rfl : x = 0 := hv; rfl
  | some v =>
    have e := value_span hv
    rw [is_reserved _ _ _ e.2, e.1]; simp [hv.ne_zero]

theorem halves {i : UInt64} {a : Nat} {b : Bool} (e : i.toNat = a * 2 + b.toNat) :
    (i / 2).toNat = a ∧ (i % 2).toNat = b.toNat := by
  have := Bool.toNat_le b
  simp only [UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- The core finds the handle that a virtio device's memory comes from. -/
theorem shared_eq {most : Nat} (k : Known t h m node most) :
    Reads (shared t m) (node.shared? t.view h) := by
  have hr := k.slots.get 8 (by decide) (by decide)
  have hv : Packs n (value m 13) (node.value? t.view h "interconnect-names") :=
    k.slots.get 13 (by decide) (by decide)
  have hi : Packs n (value m 12) (node.value? t.view h "interconnects") :=
    k.slots.get 12 (by decide) (by decide)
  have hp : Reads (number t (value m 8) 0) (node.number? t.view h "memory-region" 0) :=
    number_eq (text := "memory-region") hr (by decide)
  have hr : Packs n (value m 8) (node.value? t.view h "memory-region") := hr
  unfold shared Node.shared?
  dsimp only
  generalize value m 8 _ = r at hr hp
  generalize node.value? t.view h "memory-region" = r' at hr
  match r' with
  | some _ => rw [ite_eq_right hr.ne_zero]; exact hp
  | none =>
    obtain rfl : r = 0 := hr
    rw [ite_eq_left rfl]
    dsimp only
    generalize value m 13 _ = x at hv
    generalize node.value? t.view h "interconnect-names" = v at hv
    match v with
    | none => obtain rfl : x = 0 := hv; exact ⟨rfl, by decide⟩
    | some v =>
      have e := value_span hv
      rw [ite_eq_right hv.ne_zero, begins_dma_mem _ _ _ e.2, e.1]
      dsimp only
      generalize value m 12 _ = y at hi
      generalize node.value? t.view h "interconnects" = u at hi
      match u with
      | none =>
        obtain rfl : y = 0 := hi
        split
        · rw [ite_eq_left (by decide)]; rfl
        · rfl
      | some u =>
        dsimp only
        by_cases c : begins t.view v "dma-mem" = true
        case neg => simp only [c, false_and, ite_false]; rfl
        have lt : (length y < 4) = ¬ 4 ≤ u.length := by
          rw [UInt64.lt_iff_toNat_lt, hi.length, Nat.not_le]; rfl
        simp only [c, true_and, ite_true, lt]
        by_cases c4 : 4 ≤ u.length
        case neg => simp only [c4, not_false_eq_true, false_and, ite_true, ite_false]; rfl
        have hz := cell_eq t (start y) (by have := hi.2.2.1; rw [hi.start]; omega)
        rw [hi.start] at hz
        have z0 : (t.cell (start y) = 0) = (t.view.big u.start 4 = 0) := by
          rw [← UInt64.toNat_inj, hz]; rfl
        simp only [c4, not_true, true_and, ite_false, z0]
        by_cases z : t.view.big u.start 4 = 0
        · simp only [z, ite_true, ne_eq, not_true, ite_false]; rfl
        · simp only [z, ite_false, ne_eq, not_false_eq_true, ite_true]
          exact ⟨hz, big4_lt _ _⟩

/-- What the core adds for a node with a window. -/
theorem windows_did {most : Nat} {found : List Finding} (k : Known t h m node most)
    (hh : Holds m found) (h0 : m.read 0 = 1) {root : Option (Nat × Nat)}
    (hc : Cells (m.read 6) root) (ho : Cells (m.read 7) (node.cells? t.view h)) :
    Did [0, 1, 9, 10, 11, 12, 13] m (windows t m)
      (node.windows t.view h root (roomIn w) found) (most + 1) := by
  have hv : Packs n (value m 11) (node.value? t.view h "dma-ranges") :=
    k.slots.get 11 (by decide) (by decide)
  have hp : Reads (number t (value m 9) 0) (node.number? t.view h "phandle" 0) :=
    number_eq (text := "phandle") (k.slots.get 9 (by decide) (by decide)) (by decide)
  have short := k.short "dma-ranges"
  unfold windows Node.windows
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  generalize value m 11 _ = x at hv
  generalize node.value? t.view h "dma-ranges" = v at hv short
  generalize number t (value m 9) 0 = y at hp
  generalize node.number? t.view h "phandle" 0 = r at hp
  generalize node.cells? t.view h = own at ho
  have pass : ∀ {a : Answer}, a = .ok found →
      (x = 0 ∨ y = 0 ∨ y = 4294967296 ∨ m.read 7 = 0 ∨ m.read 6 = 0) →
      Did [0, 1, 9, 10, 11, 12, 13] m (if x = 0 ∨ y = 0 ∨ y = 4294967296 ∨ m.read 7 = 0 ∨
        m.read 6 = 0 then put m 0 0 else ranged t (finding m 12 0 0 y) x (m.read 7 / 4)
          (m.read 6 / 4 * 4 + m.read 7 % 4)) a (most + 1) := by
    rintro a rfl c; rw [ite_eq_left c]; exact nothing_did hh _ _ (by simp)
  match v, r, own, root with
  | none, _, _, _ => exact pass rfl (.inl hv)
  | some _, none, _, _ => exact pass rfl (.inr (.inr (.inl hp)))
  | some _, some _, none, _ => exact pass rfl (.inr (.inr (.inr (.inl ho))))
  | some _, some _, some _, none => exact pass rfl (.inr (.inr (.inr (.inr hc))))
  | some v, some r, some (lead, s), some (a, z) =>
    dsimp only
    by_cases r0 : r = 0
    · rw [ite_eq_left r0]
      exact pass rfl (.inr (.inl (UInt64.toNat_inj.mp (hp.1.trans r0))))
    rw [ite_eq_right r0]
    have ne : ¬ (x = 0 ∨ y = 0 ∨ y = 4294967296 ∨ m.read 7 = 0 ∨ m.read 6 = 0) := by
      have h1 := hp.1; have h2 := hp.2
      have o1 := ho.1; have o2 := ho.2.1; have c1 := hc.1; have c2 := hc.2.1
      rintro (e | e | e | e | e)
      · exact hv.ne_zero e
      · rw [e] at h1; exact r0 h1.symm
      · rw [e] at h1; simp at h1; omega
      · rw [e] at o1; simp at o1; omega
      · rw [e] at c1; simp at c1; omega
    rw [ite_eq_right ne]
    obtain ⟨o1, o2, o3⟩ := ho
    obtain ⟨c1, c2, c3⟩ := hc
    have hl : (m.read 7 / 4).toNat = lead ∧ lead ≤ 2 := by
      simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have hx : Cells (m.read 6 / 4 * 4 + m.read 7 % 4) (some (a, s)) := by
      refine ⟨?_, c2, o3⟩
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod,
        UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    have q := finding_quiet m 12 0 0 y
    have d := ranged_did (t := t) hv (q.holds _ hh) (finding_making k
      (f := { kind := .window, name := node.name, link := r }) rfl rfl rfl rfl hp.1)
      (by simpa [finding] using h0) hl hx (short v rfl)
    exact ((q.mono (l' := [0, 1, 9, 10, 11, 12, 13]) (by simp) (Nat.le_refl _)).then
      (d.mono (by simp) (Nat.le_refl _))).mono (List.Subset.refl _) (by omega)

/-- What the core adds for a reserved node. -/
theorem describeKept_did {most : Nat} {found : List Finding} (k : Known t h m node most)
    (hh : Holds m found) (h0 : m.read 0 = 1) {cells : Option (Nat × Nat)}
    (hc : Cells (m.read 6) cells) :
    Did [0, 1, 9, 10, 11, 12, 13] m (describeKept t m)
      (node.describeKept t.view h cells (roomIn w) found) (2 * most + 1) := by
  unfold describeKept Node.describeKept Node.device?
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [device_type_memory k.slots]
  cases (node.value? t.view h "device_type").any (is t.view · "memory")
  case true => exact nothing_did hh _ _ (by simp)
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
  suffices d : Did [0, 1, 9, 10, 11, 12, 13] m1 _ _ (most + 1) from
    (q'.then d).mono (List.Subset.refl _) (by omega)
  obtain hk : m1.read 13 = UInt64.ofNat (codeOf o) := by
    apply UInt64.toNat_inj.mp; rw [hk]
    rcases o with _ | o
    · rfl
    · cases o <;> rfl
  simp only [hk]
  rcases o with _ | o
  · exact nothing_did hh1 _ _ (by simp)
  cases o
  case virtio =>
    have hp : Reads (shared t m1) (node.shared? t.view h) := shared_eq k1
    show Did _ _ (if shared t m1 = 4294967296 then m1 else
      placed t (finding m1 13 0 0 (shared t m1)) (m1.read 6)) _ _
    simp only
    generalize node.shared? t.view h = r at hp
    generalize shared t m1 = y at hp
    match r with
    | none =>
      obtain rfl : y = 4294967296 := hp
      exact malformed_did h01 _ _
    | some r =>
      have ne : y ≠ 4294967296 := by
        rintro rfl; have h1 := hp.1; have h2 := hp.2; simp at h1; omega
      rw [ite_eq_right ne]
      exact finding_placed k1 hh1 h01 (f := { kind := .kept, name := node.name, link := r })
        rfl rfl rfl rfl hp.1 hc1
  all_goals exact nothing_did hh1 _ _ (by simp)

theorem describe_did {most : Nat} {found : List Finding} (k : Known t h m node most)
    (hh : Holds m found) (h0 : m.read 0 = 1) {cells : Option (Nat × Nat)}
    (hc : Cells (m.read 6) cells) (ho : Cells (m.read 7) (node.cells? t.view h)) :
    Did [0, 1, 9, 10, 11, 12, 13] m (describe t m)
      (node.describe t.view h cells (roomIn w) found) (2 * most + 1) := by
  unfold describe Node.describe
  rw [inUse_eq k.slots]
  cases node.inUse t.view h
  case false =>
    rw [isKept_eq k.slots]
    cases node.isKept t.view h
    · exact nothing_did hh _ _ (by simp)
    · exact describeKept_did k hh h0 hc
  simp only [ite_true, Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  unfold Node.device?
  rw [device_type_memory k.slots]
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
  have ho1 : Cells (m1.read 7) (node.cells? t.view h) := by
    rw [q.keeps 7 (by decide) (by decide)]; exact ho
  clear q k hh h0 hc ho
  suffices d : Did [0, 1, 9, 10, 11, 12, 13] m1 _ _ (most + 1) from
    (q'.then d).mono (List.Subset.refl _) (by omega)
  clear q'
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
  · exact windows_did k1 hh1 h01 hc1 ho1
  cases o
  case memory => exact plain .memory
  case reserved => exact plain .reserved
  case unmapped => exact plain .unmapped
  case pool => exact plain .pool
  case distributor => exact plain .distributor
  case cpuInterface => exact plain .cpuInterface
  case uart => exact plain .uart
  case clock => exact plain .clock
  case window => exact plain .window
  case kept => exact plain .kept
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
    have hp : Reads (shared t m1) (node.shared? t.view h) := shared_eq k1
    show Did _ _ (if interrupt t m1 0 = 0 ∨ shared t m1 = 4294967296 then m1 else
      placed t (finding m1 9 (interrupt t m1 0 / 2) (interrupt t m1 0 % 2)
        (shared t m1)) (m1.read 6)) _ _
    simp only
    generalize node.interrupt? t.view h 0 = i at hi
    generalize interrupt t m1 0 = x at hi
    generalize node.shared? t.view h = r at hp
    generalize shared t m1 = y at hp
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

-- SPDX-License-Identifier: MIT
import Cada.Heap.Refinement
import Cada.Heap.Theorems
import LeanBoot.MemoryMap.Theorems
import LeanBoot.SmallBlocks.Spec

/-!
# Small blocks of the pool: one region

What a region gives out lies inside it, never overlaps, and is as large as was asked. All of
it follows from what Cada proves of its heap.
-/

namespace LeanBoot.Spec.SmallBlocks

open LeanBoot.MemoryMap

/-- A heap that is set up as `Ours` says, and the blocks that were given out of it. -/
structure Region.Good (r : Region) : Prop where
  /-- The heap is one that its calls can lead to. -/
  inv : r.heap.Invariant
  /-- It is set up as it should be. -/
  ours : Ours r.heap.config
  /-- Each block is one of the heap's allocations, which is at least as large. -/
  blocks : ∃ l : List (Cada.Heap.Span × Nat), (l.map (·.1)).Perm r.heap.live ∧
    r.blocks = l.map (fun x => ⟨r.base + x.1.offset, x.2⟩) ∧ ∀ x ∈ l, 0 < x.2 ∧ x.2 ≤ x.1.size

theorem begun_good {h : Cada.Heap.State} (b : Begun h) (kind : Kind) (base : Nat) :
    Region.Good ⟨kind, base, h, []⟩ := by
  obtain ⟨c, o, e⟩ := b
  obtain ⟨h1, h2, h3⟩ := Cada.Heap.start_spec e
  exact ⟨h1, h2 ▸ o, [], by simp [h3], rfl, by simp⟩

theorem live_inside {r : Region} (g : r.Good) {x : Cada.Heap.Span} (h : x ∈ r.heap.live) :
    x.offset + x.size ≤ size := by
  obtain ⟨y, hy, -, h2⟩ := Cada.Heap.live_inside g.inv h
  rw [g.ours.region] at hy
  cases List.mem_singleton.mp hy
  simpa [size, order, Cada.Block.stop, Cada.Block.size] using h2

/-- A block lies inside its region, and has a byte. -/
theorem Region.Good.inside {r : Region} (g : r.Good) {b : Span} (h : b ∈ r.blocks) :
    r.base ≤ b.start ∧ b.start + b.length ≤ r.base + size ∧ 0 < b.length := by
  obtain ⟨l, p, e, s⟩ := g.blocks
  rw [e] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  have := live_inside g (p.mem_iff.mp (List.mem_map_of_mem hx))
  have := s x hx
  dsimp only
  omega

/-- Allocations that start at the same place are the same. -/
theorem same_live {h : Cada.Heap.State} (i : h.Invariant) {x y : Cada.Heap.Span}
    (hx : x ∈ h.live) (hy : y ∈ h.live) (e : x.offset = y.offset) : x = y := by
  have px := Cada.Heap.live_pos hx
  have py := Cada.Heap.live_pos hy
  have d := Cada.Heap.live_pairwise i
  obtain ⟨pre, post, l⟩ := List.append_of_mem hx
  rw [l] at d hy
  obtain ⟨-, d2, d3⟩ := List.pairwise_append.mp d
  have d2 := (List.pairwise_cons.mp d2).1
  rcases List.mem_append.mp hy with hy | hy
  · have := d3 y hy x List.mem_cons_self
    simp only [Cada.Heap.Span.Disjoint] at this
    omega
  · rcases List.mem_cons.mp hy with hy | hy
    · exact hy.symm
    · have := d2 y hy
      simp only [Cada.Heap.Span.Disjoint] at this
      omega

/-- No two blocks of a region overlap. -/
theorem Region.Good.apart {r : Region} (g : r.Good) : r.blocks.Pairwise Span.Apart := by
  obtain ⟨l, p, e, s⟩ := g.blocks
  have h := (p.pairwise_iff fun h => h.symm).mpr (Cada.Heap.live_pairwise g.inv)
  rw [e]
  rw [List.pairwise_map] at h ⊢
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb h => ?_) h
  have := s a ha
  have := s b hb
  simp only [Cada.Heap.Span.Disjoint, Span.Apart] at *
  omega

/-- What giving out a block does to a region. -/
theorem Region.Good.give {r r' : Region} (g : r.Good) {bytes a : Nat}
    (h : r.give bytes = some (a, r')) : r'.Good ∧ r'.kind = r.kind ∧ r'.base = r.base ∧
      r'.blocks = ⟨a, max bytes 1⟩ :: r.blocks ∧ ∃ n, a = r.base + 64 * n := by
  unfold Region.give at h
  split at h
  next span heap e =>
    cases h
    obtain ⟨h1, h2, h3, h4, h5⟩ := Cada.Heap.alloc_spec g.inv e
    obtain ⟨n, hn⟩ := h5
    have pos : 0 < span.size := Cada.Heap.live_pos (h3.mem_iff.mpr List.mem_cons_self)
    obtain ⟨l, p, e, s⟩ := g.blocks
    refine ⟨⟨h1, h2 ▸ g.ours, (span, max bytes 1) :: l, ?_, ?_, ?_⟩, rfl, rfl, rfl, n, ?_⟩
    · exact (p.cons span).trans h3.symm
    · simp [e]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · dsimp only; omega
      · exact s x hx
    · rw [hn]; rfl
  next => cases h

/-- What taking back a block does. -/
theorem Region.Good.back {r r' : Region} (g : r.Good) {a : Nat} (i : r.Holds a)
    (h : r.back a = some r') : r'.Good ∧ r'.kind = r.kind ∧ r'.base = r.base ∧
      ∃ n, r.blocks.Perm (⟨a, n⟩ :: r'.blocks) := by
  unfold Region.back at h
  split at h
  next heap e =>
    cases h
    have f := Cada.Heap.free_spec g.inv (a - r.base)
    rw [e] at f
    obtain ⟨h1, h2, span, h3, h4⟩ := f
    obtain ⟨l, p, e, s⟩ := g.blocks
    have ha : r.base ≤ a := i.1
    -- The first pair at that address, which is the allocation that was freed.
    have there : span ∈ l.map (·.1) := p.mem_iff.mpr (h4.mem_iff.mpr List.mem_cons_self)
    obtain ⟨y, hy, ey⟩ := List.mem_map.mp there
    obtain ⟨x, l1, l2, n1, hx, el, er⟩ := List.exists_of_eraseP
      (p := fun x : Cada.Heap.Span × Nat => decide (r.base + x.1.offset = a)) hy
      (by simp only [decide_eq_true_eq, ey]; omega)
    simp only [decide_eq_true_eq] at hx
    have same : x.1 = span := same_live g.inv
      (p.mem_iff.mp (List.mem_map_of_mem (by rw [el]; simp))) (h4.mem_iff.mpr List.mem_cons_self)
      (by omega)
    have cut : l.Perm (x :: (l1 ++ l2)) := by rw [el]; exact List.perm_middle
    have blocks : r.blocks.eraseP (·.start = a) =
        (l1 ++ l2).map fun x => (⟨r.base + x.1.offset, x.2⟩ : Span) := by
      rw [e, List.eraseP_map, ← er]; rfl
    refine ⟨⟨h1, h2 ▸ g.ours, l1 ++ l2, ?_, blocks, fun x hx => s x ?_⟩, rfl, rfl, x.2, ?_⟩
    · have := ((cut.map (·.1)).symm.trans p).trans h4
      rw [List.map_cons, same] at this
      exact this.cons_inv
    · exact cut.mem_iff.mpr (List.mem_cons_of_mem _ hx)
    · dsimp only
      rw [blocks, e]
      have := cut.map fun x => (⟨r.base + x.1.offset, x.2⟩ : Span)
      rwa [List.map_cons, hx] at this
  next => cases h

/-- A region that was just taken has room for any small block. -/
theorem begun_gives {h : Cada.Heap.State} (b : Begun h) (kind : Kind) (base : Nat) {bytes : Nat}
    (le : bytes ≤ small) : ∃ a r, Region.give ⟨kind, base, h, []⟩ bytes = some (a, r) := by
  obtain ⟨c, o, e⟩ := b
  obtain ⟨h1, h2, h3⟩ := Cada.Heap.start_spec e
  have hr : ∃ i, Cada.Heap.route h.config bytes align = .ok (.small i) := by
    unfold Cada.Heap.route
    have l2 : Nat.log2 align = 6 := by decide
    have : Cada.Heap.roundUp (max bytes 1) (max align Cada.Heap.smallStep) ≤ Cada.Heap.smallMax := by
      show (max bytes 1 + 64 - 1) / 64 * 64 ≤ 4096
      unfold small at le
      omega
    simp only [h2, l2, o.aligned]
    rw [ite_eq_left (by decide), ite_eq_left this]
    exact ⟨_, rfl⟩
  obtain ⟨i, hr⟩ := hr
  have hi := (Cada.Heap.route_small hr).1
  unfold Region.give
  split
  next span heap _ => exact ⟨_, _, rfl⟩
  next why x =>
    refine absurd ⟨⟨0, 12⟩, ?_, ?_⟩ ((Cada.Heap.alloc_small_refuses_iff h1 hr why).mp x).2.1
    · rw [h2]; exact (o.slabs i hi).symm
    · have hc : h.tree.config = ⟨12, [⟨0, order⟩]⟩ := by rw [h1.2.2.1, h2, o.region]
      have hl : h.tree.live = [] := by
        have p := h1.2.2.2.1
        have hs : h.slabs = [] ∧ h.large = [] := by
          have e' := e
          unfold Cada.Heap.start at e'
          split at e'
          next =>
            have none : c.reserve = [] := by
              refine List.flatMap_eq_nil_iff.mpr fun i hi => ?_
              have hi := List.mem_range.mp hi
              have : c.reserved i = 0 := by
                show (c.budget i + c.slots i - 1) / c.slots i = 0
                rw [o.budgets i hi]
                generalize c.slots i = n
                rcases Nat.eq_zero_or_pos n with rfl | pos
                · rfl
                · exact Nat.div_eq_of_lt (by omega)
              rw [this]; rfl
            split at e'
            · cases e'
            · next placed tree pl =>
              cases e'
              have := (Cada.BlockTree.place_spec pl).1
              rw [none] at this
              have := this.eq_nil
              simp only [List.map_eq_nil_iff] at this
              simp [this]
          · cases e'
        rw [hs.1, hs.2] at p
        exact p.eq_nil
      refine ⟨by simp [Cada.Block.Aligned], ⟨⟨0, order⟩, by rw [hc]; simp, ?_⟩, by simp [hl]⟩
      simp [Cada.Block.Inside, Cada.Block.stop, Cada.Block.size, order]

end LeanBoot.Spec.SmallBlocks

/-!
# Small blocks of the pool: the promises

The memory services as the firmware has them: the linked calls of the memory map, and Cada's heap
for the regions. They keep every promise that the map keeps alone. `SmallBlocks.Refinement` ties
the heap to its linked calls.
-/

namespace LeanBoot.Core.SmallBlocks

open LeanBoot.MemoryMap LeanBoot.Spec.SmallBlocks

/-- The linked calls of the memory map, alone. -/
noncomputable abbrev maps (c : Core.MemoryMap.Sizes) : Machine := Core.MemoryMap.services c

/-- The memory services that run. They start with a map as it was set up and no region. What the
heaps of regions to come were set up with is `Ours`, and they have given out nothing. -/
noncomputable def services (c : Core.MemoryMap.Sizes) : Machine where
  State := State
  start mem s := (maps c).start mem s.map ∧ s.regions = [] ∧ ∀ h ∈ s.idle, Begun h
  step := step (maps c).step
  map s := s.map.map
  key s := s.map.key
  ended s := s.map.ended
  paged s := s.map.Paged
  blocks := State.blocks
  pool s := s.map.Pool
  capacity := (maps c).capacity

variable {c : Core.MemoryMap.Sizes} {mem : Memory} {s s' : State} {m : Spec.MemoryMap.State}

/-- The states of the map alone. -/
abbrev Reached (c : Core.MemoryMap.Sizes) (mem : Memory) (m : Spec.MemoryMap.State) : Prop :=
  Reachable ((maps c).start mem) (maps c).step m

/-! ## The blocks of the map -/

theorem Reached.good (h : Reached c mem m) : Spec.MemoryMap.Good (Core.Rows.room c.words) m :=
  (Spec.MemoryMap.always (Core.MemoryMap.services_reach c h)).good

/-- A block starts on a page, but not at 0, and all of its pages are the pool's. -/
theorem Reached.block (h : Reached c mem m) {b : Span} (hb : b ∈ m.blocks) :
    b.start ≠ 0 ∧ b.start % 4096 = 0 ∧ 0 < b.length ∧ ∀ x, b.Holds x → m.Pool (x / 4096) := by
  obtain ⟨r, hr, o, rfl⟩ := Spec.MemoryMap.mem_blocks.mp hb
  obtain ⟨h1, h2, h3⟩ := (h.good.sound r hr).block o
  refine ⟨by dsimp only; omega, by dsimp only; omega, h1, fun x hx => ⟨r, hr, o, ?_⟩⟩
  simp only [Span.Holds, Spec.MemoryMap.Run.stop] at *
  omega

/-- Two blocks that share a byte are one. -/
theorem Reached.same (h : Reached c mem m) {a b : Span} (ha : a ∈ m.blocks) (hb : b ∈ m.blocks)
    {x : Nat} (hx : a.Holds x) (hy : b.Holds x) : a = b := by
  obtain ⟨r, hr, o, rfl⟩ := Spec.MemoryMap.mem_blocks.mp ha
  obtain ⟨r', hr', o', rfl⟩ := Spec.MemoryMap.mem_blocks.mp hb
  have h2 := ((h.good.sound r hr).block o).2.1
  have h2' := ((h.good.sound r' hr').block o').2.1
  simp only [Span.Holds] at hx hy
  have := Spec.MemoryMap.same_run h.good.ordered (p := x / 4096) hr hr'
    (by simp only [Spec.MemoryMap.Run.stop]; omega) (by simp only [Spec.MemoryMap.Run.stop]; omega)
  rw [this]

/-- A page of the pool was not handed out by `AllocatePages`. -/
theorem Reached.pool_not_paged (h : Reached c mem m) {p : Nat} (hp : m.Pool p) : ¬ m.Paged p := by
  obtain ⟨r, hr, o, hp⟩ := hp
  exact Spec.MemoryMap.not_paged h.good hr (by simp [o]) hp

/-- A block stays until a program frees it. -/
theorem Reached.stays (h : Reached c mem m) {b : Span} (hb : b ∈ m.blocks) {call : Call}
    (free : ∀ a, call = .freePool a → m.ended = false → a ≠ b.start) :
    b ∈ ((maps c).step m call).1.blocks := by
  have k := Core.MemoryMap.services_kept c
  cases e : m.ended with
  | true => rw [(k.ended_refuses mem m call h).1 e]; exact hb
  | false =>
    have o := k.hands_over mem m call h
    generalize (maps c).step m call = y at *
    obtain ⟨m', reply⟩ := y
    cases call <;> cases reply <;> try exact (o.1.mem_iff).mpr hb
    case allocatePool.block => exact o.1.mem_iff.mpr (List.mem_cons_of_mem _ hb)
    case freePages.done => exact o.2.2.2.1.mem_iff.mpr hb
    case freePool.done a =>
      obtain ⟨⟨n, p⟩, -⟩ := o
      rcases List.mem_cons.mp (p.mem_iff.mp hb) with rfl | hb
      · exact absurd rfl (free a rfl e)
      · exact hb

/-! ## What is always true -/

/-- What is true after any calls. -/
structure Always (c : Core.MemoryMap.Sizes) (mem : Memory) (s : State) : Prop where
  /-- The map is one that its own calls lead to. -/
  map : Reached c mem s.map
  /-- The heaps to come are as they were set up. -/
  idle : ∀ h ∈ s.idle, Begun h
  /-- The regions are good. -/
  good : ∀ r ∈ s.regions, r.Good
  /-- Each is a block of the map. -/
  block : ∀ r ∈ s.regions, ⟨r.base, size⟩ ∈ s.map.blocks
  /-- The map shows it as what it is for. -/
  kind : ∀ r ∈ s.regions, ∀ x, r.Holds x → Shows s.map.map r.kind (x / 4096)
  /-- No two are the same. -/
  once : s.regions.Pairwise fun a b => a.base ≠ b.base

theorem size_pos : 0 < size := by decide

theorem holds_base (r : Region) : r.Holds r.base := ⟨Nat.le_refl _, by have := size_pos; omega⟩

/-- An address in a region is not at the start of a block of the map, but for the region's. -/
theorem Always.base (h : Always c mem s) {r : Region} (hr : r ∈ s.regions) {b : Span}
    (hb : b ∈ s.map.blocks) (x : r.Holds b.start) : b.start = r.base := by
  have := h.map.same (h.block r hr) hb (x := b.start) x
    ⟨Nat.le_refl _, by have := (h.map.block hb).2.2.1; omega⟩
  rw [← this]

/-- Every byte that is handed out is one that the map alone has handed out. -/
theorem Always.live (h : Always c mem s) {x : Nat} (l : (services c).Live s x) :
    (maps c).Live s.map x := by
  rcases l with l | ⟨b, hb, l⟩
  · exact .inl l
  · rcases List.mem_append.mp hb with hb | hb
    · exact .inr ⟨b, (List.mem_filter.mp hb).1, l⟩
    · obtain ⟨r, hr, hb⟩ := List.mem_flatMap.mp hb
      have := (h.good r hr).inside hb
      simp only [Span.Holds] at l
      exact .inr ⟨_, h.block r hr, by simp only [Span.Holds]; omega⟩

/-- A region in place of one at the same address and of the same kind. -/
theorem Always.swap (h : Always c mem s) {pre post : List Region} {r r' : Region}
    (e : s.regions = pre ++ r :: post) (g : r'.Good) (k : r'.kind = r.kind) (b : r'.base = r.base) :
    Always c mem { s with regions := pre ++ r' :: post } := by
  have old : ∀ x ∈ pre ++ r' :: post, x = r' ∨ x ∈ s.regions := by
    intro x hx; rw [e]; simp only [List.mem_append, List.mem_cons] at *; grind
  have hr : r ∈ s.regions := by rw [e]; simp
  refine ⟨h.map, h.idle, fun x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_, ?_⟩
  · rcases old x hx with rfl | hx
    · exact g
    · exact h.good x hx
  · rcases old x hx with rfl | hx
    · rw [b]; exact h.block r hr
    · exact h.block x hx
  · rcases old x hx with rfl | hx
    · rw [k]; exact h.kind r hr y (by simpa only [Region.Holds, b] using hy)
    · exact h.kind x hx y hy
  · have o := h.once
    rw [e] at o
    simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at o ⊢
    rw [b]; exact o

/-- The blocks of the map that are no regions depend on where the regions are, and on nothing
else. -/
theorem swap_blocks {pre post : List Region} {r r' : Region} (e : s.regions = pre ++ r :: post)
    (b : r'.base = r.base) : ∃ rest, s.blocks.Perm (r.blocks ++ rest) ∧
      ({ s with regions := pre ++ r' :: post } : State).blocks.Perm (r'.blocks ++ rest) := by
  refine ⟨s.map.blocks.filter (fun b => !s.regions.any (·.base = b.start)) ++
    (pre.flatMap (·.blocks) ++ post.flatMap (·.blocks)), ?_, ?_⟩
  all_goals
    unfold State.blocks
    simp only [e, List.any_append, List.any_cons, List.flatMap_append, List.flatMap_cons, b]
    exact (List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)).trans
      (List.perm_append_comm_assoc _ _ _)

/-! ## One call -/

/-- What may come before a small block is given out: nothing, or a new region. -/
structure Opened (c : Core.MemoryMap.Sizes) (mem : Memory) (s s' : State) : Prop where
  /-- All is still well. -/
  always : Always c mem s'
  /-- Boot services had not ended. -/
  ran : s.map.ended = false
  /-- They still have not. -/
  runs : s'.map.ended = false
  /-- Nothing is given out. -/
  blocks : s'.blocks.Perm s.blocks
  /-- Not by pages either. -/
  paged : ∀ p, s'.map.Paged p ↔ s.map.Paged p
  /-- The pool grows by free pages only. -/
  pool : ∀ p, s'.map.Pool p → s.map.Pool p ∨ Free s.map.map p
  /-- The map did nothing, or answered a call. -/
  step : s'.map = s.map ∨ ∃ call, s'.map = ((maps c).step s.map call).1

/-- What a call does. -/
inductive Did (c : Core.MemoryMap.Sizes) (mem : Memory) (s : State) : Call → State → Reply → Prop where
  /-- The map answers. -/
  | direct (call : Call) (free : ∀ a, call = .freePool a → s.map.ended = false →
      ∀ r ∈ s.regions, ¬ r.Holds a) :
      Did c mem s call { s with map := ((maps c).step s.map call).1 } ((maps c).step s.map call).2
  /-- A region gives out a block. -/
  | gave {s₁ : State} {pre post : List Region} {r r' : Region} {bytes a : Nat}
      (o : Opened c mem s s₁) (e : s₁.regions = pre ++ r :: post) (g : r.give bytes = some (a, r')) :
      Did c mem s (.allocatePool r.kind bytes) { s₁ with regions := pre ++ r' :: post } (.block a)
  /-- A region takes one back. -/
  | back {pre post : List Region} {r r' : Region} {a : Nat} (runs : s.map.ended = false)
      (e : s.regions = pre ++ r :: post) (i : r.Holds a) (g : r.back a = some r') :
      Did c mem s (.freePool a) { s with regions := pre ++ r' :: post } .done
  /-- No block starts there. -/
  | unknown (a : Nat) (runs : s.map.ended = false) :
      Did c mem s (.freePool a) s (.refused .invalidParameter)

theorem giveFrom_some {kind : Kind} {bytes a : Nat} : ∀ {rs rs' : List Region},
    giveFrom kind bytes rs = some (a, rs') → ∃ pre r post r', rs = pre ++ r :: post ∧
      rs' = pre ++ r' :: post ∧ r.kind = kind ∧ r.give bytes = some (a, r') := by
  intro rs
  induction rs with
  | nil => intro _ h; cases h
  | cons r rest ih =>
    intro rs' h
    unfold giveFrom at h
    split at h
    next a' r' e =>
      cases h
      split at e
      next k => exact ⟨[], r, rest, r', rfl, rfl, k, e⟩
      next => cases e
    next =>
      obtain ⟨⟨a', rest'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      obtain ⟨pre, x, post, x', h1, h2, h3⟩ := ih h1
      exact ⟨r :: pre, x, post, x', by rw [h1]; rfl, by rw [h2]; rfl, h3⟩

theorem backTo_none {a : Nat} : ∀ {rs : List Region}, backTo a rs = none →
    ∀ r ∈ rs, ¬ r.Holds a := by
  intro rs
  induction rs with
  | nil => simp
  | cons r rest ih =>
    intro h
    unfold backTo at h
    split at h
    · cases h
    next n => exact List.forall_mem_cons.mpr ⟨n, ih (Option.map_eq_none_iff.mp h)⟩

theorem backTo_some {a : Nat} : ∀ {rs rs' : List Region}, backTo a rs = some (some rs') →
    ∃ pre r post r', rs = pre ++ r :: post ∧ rs' = pre ++ r' :: post ∧ r.Holds a ∧
      r.back a = some r' := by
  intro rs
  induction rs with
  | nil => intro _ h; cases h
  | cons r rest ih =>
    intro rs' h
    unfold backTo at h
    split at h
    next i =>
      obtain ⟨r', h1, h2⟩ := Option.map_eq_some_iff.mp (Option.some.inj h)
      exact ⟨[], r, rest, r', rfl, h2.symm, i, h1⟩
    next =>
      obtain ⟨x, h1, h2⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rest', h2, h3⟩ := Option.map_eq_some_iff.mp h2
      obtain ⟨pre, y, post, y', e1, e2, h4⟩ := ih (h1.trans (congrArg some h2))
      exact ⟨r :: pre, y, post, y', by rw [e1]; rfl, by rw [← h3, e2]; rfl, h4⟩

theorem Opened.refl (h : Always c mem s) (runs : s.map.ended = false) : Opened c mem s s :=
  ⟨h, runs, runs, .refl _, fun _ => Iff.rfl, fun _ => .inl, .inl rfl⟩

/-- Taking a region from the map. -/
theorem Always.opens (h : Always c mem s) (runs : s.map.ended = false) {kind : Kind}
    {heap : Cada.Heap.State} {idle : List Cada.Heap.State} (e : s.idle = heap :: idle) {base : Nat}
    (g : (maps c).step s.map (.allocatePool kind size) = (m, .block base)) :
    Opened c mem s ⟨m, s.regions ++ [⟨kind, base, heap, []⟩], idle⟩ := by
  have k := Core.MemoryMap.services_kept c
  have fresh := k.handed_out_once mem s.map (.allocatePool kind size) base h.map (by rw [g])
  have hands := k.hands_over mem s.map (.allocatePool kind size) h.map
  have right := k.kind_right mem s.map (.allocatePool kind size) h.map
  have grows := k.pool_from_free mem s.map (.allocatePool kind size)
  have ends := k.ends_at_exit mem s.map (.allocatePool kind size) h.map
  have reach : Reached c mem ((maps c).step s.map (.allocatePool kind size)).1 := .step _ h.map
  have stays := fun {b} (hb : b ∈ s.map.blocks) =>
    h.map.stays hb (call := .allocatePool kind size) (fun _ x => by cases x)
  rw [g] at hands right grows ends reach stays
  have wants : (Call.allocatePool kind size).wants = size := Nat.max_eq_left size_pos
  rw [wants] at fresh right
  have hold : Span.Holds ⟨base, size⟩ base := holds_base ⟨kind, base, heap, []⟩
  -- No block of the map started there before.
  have new : ∀ b ∈ s.map.blocks, b.start ≠ base := fun b hb x =>
    (fresh.2.2 base hold).1 (.inr ⟨b, hb, by
      have := (h.map.block hb).2.2.1
      exact ⟨by omega, by omega⟩⟩)
  obtain ⟨blocks, paged⟩ := hands
  have blocks : m.blocks.Perm (⟨base, size⟩ :: s.map.blocks) := blocks
  refine ⟨⟨reach, fun x hx => h.idle x (by rw [e]; exact List.mem_cons_of_mem _ hx), ?_, ?_, ?_, ?_⟩,
    runs, ?_, ?_, paged, fun p => grows p h.map, .inr ⟨_, by rw [g]⟩⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h.good r hr
    · cases List.mem_singleton.mp hr
      exact begun_good (h.idle heap (by rw [e]; exact List.mem_cons_self)) kind base
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact stays (h.block r hr)
    · cases List.mem_singleton.mp hr
      exact blocks.mem_iff.mpr List.mem_cons_self
  · intro r hr x hx
    rcases List.mem_append.mp hr with hr | hr
    · exact right.2 x r.kind (.inr ⟨_, h.block r hr, hx⟩) (.inr ⟨_, stays (h.block r hr), hx⟩)
        (h.kind r hr x hx)
    · cases List.mem_singleton.mp hr
      exact right.1 base kind rfl rfl x hx
  · refine List.pairwise_append.mpr ⟨h.once, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    cases List.mem_singleton.mp hb
    exact new _ (h.block a ha)
  · have : ¬ m.ended = true := fun x => by
      rcases ends.mp x with x | ⟨x, -⟩
      · rw [show s.map.ended = true from x] at runs; cases runs
      · cases x
    simpa using this
  · unfold State.blocks
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.Perm.append_right _ ((blocks.filter _).trans ?_)
    rw [List.filter_cons_of_neg (by simp)]
    refine .of_eq (List.filter_congr fun b hb => ?_)
    have := (new b hb).symm
    simp [this]

theorem step_did (h : Always c mem s) (call : Call) :
    Did c mem s call ((services c).step s call).1 ((services c).step s call).2 := by
  show Did c mem s call (step (maps c).step s call).1 (step (maps c).step s call).2
  unfold step
  split
  next e => exact .direct call fun _ _ x => by rw [e] at x; cases x
  next e =>
    have e : s.map.ended = false := by simpa using e
    split
    next kind bytes =>
      have direct : Did c mem s (.allocatePool kind bytes)
          (s.direct (maps c).step (.allocatePool kind bytes)).1
          (s.direct (maps c).step (.allocatePool kind bytes)).2 := .direct _ fun _ x => by cases x
      split
      next small =>
        unfold State.small
        split
        next a rs g =>
          obtain ⟨pre, r, post, r', h1, h2, h3, h4⟩ := giveFrom_some g
          subst h2 h3
          exact .gave (.refl h e) h1 h4
        next =>
          split
          · exact direct
          next heap idle i =>
            generalize g : (maps c).step s.map (.allocatePool kind size) = y
            obtain ⟨map, _ | base | why⟩ := y
            case block =>
              obtain ⟨a, r, x⟩ := begun_gives (h.idle heap (by rw [i]; exact List.mem_cons_self))
                kind base small.2
              simp only [x]
              exact .gave (post := []) (h.opens e i g) rfl x
            all_goals exact direct
      next => exact direct
    next a =>
      split
      next n => exact .direct _ fun _ x _ => by cases x; exact backTo_none n
      next => exact .unknown a e
      next rs g =>
        obtain ⟨pre, r, post, r', h1, h2, h3, h4⟩ := backTo_some g
        subst h2
        exact .back e h1 h3 h4
    next x y => exact .direct call fun a z => absurd z (y a)

/-! ## After any calls -/

theorem starts_always (h : (services c).start mem s) : Always c mem s := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨.start h1, h3, by simp [h2], by simp [h2], by simp [h2], by simp [h2]⟩

theorem Did.always {call : Call} {reply : Reply} (h : Always c mem s)
    (d : Did c mem s call s' reply) : Always c mem s' := by
  cases d with
  | direct _ free =>
    have stays := fun r (hr : r ∈ s.regions) =>
      h.map.stays (h.block r hr) (call := call) fun a x e y =>
        free a x e r hr (y ▸ holds_base r)
    refine ⟨.step _ h.map, h.idle, h.good, stays, fun r hr x hx => ?_, h.once⟩
    exact ((Core.MemoryMap.services_kept c).kind_right mem s.map call h.map).2 x r.kind
      (.inr ⟨_, h.block r hr, hx⟩) (.inr ⟨_, stays r hr, hx⟩) (h.kind r hr x hx)
  | gave o e g =>
    have := (o.always.good _ (by rw [e]; simp)).give g
    exact o.always.swap e this.1 this.2.1 this.2.2.1
  | back _ e i g =>
    have := (h.good _ (by rw [e]; simp)).back i g
    exact h.swap e this.1 this.2.1 this.2.2.1
  | unknown => exact h

theorem always (h : Reachable ((services c).start mem) (services c).step s) : Always c mem s := by
  induction h with
  | start h => exact starts_always h
  | step call _ ih => exact (step_did ih call).always ih

/-! ## The promises -/

theorem same_base {rs : List Region} (o : rs.Pairwise fun a b => a.base ≠ b.base) {q r : Region}
    (hq : q ∈ rs) (hr : r ∈ rs) (e : q.base = r.base) : q = r := by
  induction rs with
  | nil => cases hq
  | cons x rest ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp o
    rcases List.mem_cons.mp hq with q1 | hq <;> rcases List.mem_cons.mp hr with r1 | hr
    · rw [q1, r1]
    · exact absurd (q1 ▸ e) (h1 r hr)
    · exact absurd (r1 ▸ e.symm) (h1 q hq)
    · exact ih h2 hq hr

theorem region_holds {r : Region} (g : r.Good) {b : Span} (hb : b ∈ r.blocks) {x : Nat}
    (hx : b.Holds x) : r.Holds x := by
  have := g.inside hb
  simp only [Span.Holds, Region.Holds] at *
  omega

/-- What a region gives out was not handed out, and is the region's. -/
theorem Always.fresh (h : Always c mem s) {r r' : Region} (hr : r ∈ s.regions) {bytes a : Nat}
    (g : r.give bytes = some (a, r')) {x : Nat} (hx : Span.Holds ⟨a, max bytes 1⟩ x) :
    r.Holds x ∧ ¬ (services c).Live s x := by
  obtain ⟨g1, -, g3, g4, -⟩ := (h.good r hr).give g
  have new : (⟨a, max bytes 1⟩ : Span) ∈ r'.blocks := by rw [g4]; exact List.mem_cons_self
  have inr : r.Holds x := by
    have := region_holds g1 new hx
    simpa only [Region.Holds, g3] using this
  refine ⟨inr, ?_⟩
  rintro (l | ⟨b, hb, l⟩)
  · exact h.map.pool_not_paged ((h.map.block (h.block r hr)).2.2.2 x inr) l
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hb, no⟩ := List.mem_filter.mp hb
      have := h.map.same hb (h.block r hr) l inr
      rw [this] at no
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at no
      exact no r hr rfl
    · obtain ⟨q, hq, hb⟩ := List.mem_flatMap.mp hb
      have both := h.map.same (h.block q hq) (h.block r hr) (region_holds (h.good q hq) hb l) inr
      cases same_base h.once hq hr (congrArg Span.start both)
      have := g1.apart
      rw [g4] at this
      have := (List.pairwise_cons.mp this).1 b hb
      simp only [Span.Apart, Span.Holds] at *
      omega

theorem Opened.live {s₁ : State} (o : Opened c mem s s₁) (x : Nat) :
    (services c).Live s₁ x ↔ (services c).Live s x := by
  constructor
  · rintro (l | ⟨b, hb, l⟩)
    · exact .inl ((o.paged _).mp l)
    · exact .inr ⟨b, o.blocks.mem_iff.mp hb, l⟩
  · rintro (l | ⟨b, hb, l⟩)
    · exact .inl ((o.paged _).mpr l)
    · exact .inr ⟨b, o.blocks.mem_iff.mpr hb, l⟩

theorem Did.hands_over {call : Call} {reply : Reply} (h : Always c mem s)
    (d : Did c mem s call s' reply) : (services c).HandsOver s s' call reply := by
  cases d with
  | direct _ free =>
    have k := Core.MemoryMap.services_kept c
    have o := k.hands_over mem s.map call h.map
    have once := fun a => k.handed_out_once mem s.map call a h.map
    have ends := (k.ended_refuses mem s.map call h.map).1
    generalize (maps c).step s.map call = y at *
    obtain ⟨m', reply⟩ := y
    have same : m'.blocks.Perm s.map.blocks →
        ({ s with map := m' } : State).blocks.Perm s.blocks :=
      fun p => List.Perm.append_right _ (p.filter _)
    cases call <;> cases reply <;> try exact ⟨same o.1, o.2⟩
    case allocatePool.block kind bytes a =>
      refine ⟨?_, o.2⟩
      refine (List.Perm.append_right (s.regions.flatMap (·.blocks)) (o.1.filter _)).trans (.of_eq ?_)
      show _ = _ :: (List.filter _ _ ++ _)
      rw [List.filter_cons_of_pos]
      · rfl
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      intro r hr e
      have := once a rfl
      refine (this.2.2 a ⟨Nat.le_refl _, Nat.lt_add_of_pos_right this.2.1⟩).1
        (.inr ⟨_, h.block r hr, ?_⟩)
      rw [← e]
      exact holds_base r
    case freePages.done => exact ⟨o.1, o.2.1, o.2.2.1, same o.2.2.2.1, o.2.2.2.2⟩
    case freePool.done a =>
      obtain ⟨⟨n, p⟩, q⟩ := o
      refine ⟨⟨n, ?_⟩, q⟩
      refine (List.Perm.append_right (s.regions.flatMap (·.blocks)) (p.filter _)).trans (.of_eq ?_)
      show _ = _ :: (List.filter _ _ ++ _)
      rw [List.filter_cons_of_pos]
      · rfl
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      intro r hr e
      refine free a rfl ?_ r hr (e ▸ holds_base r)
      cases x : s.map.ended
      · rfl
      · cases ends x
  | gave o e g =>
    obtain ⟨-, -, b, l, -⟩ := (o.always.good _ (by rw [e]; simp)).give g
    obtain ⟨rest, p, q⟩ := swap_blocks e b
    refine ⟨q.trans ?_, o.paged⟩
    rw [l]
    exact .cons _ (p.symm.trans o.blocks)
  | back _ e i g =>
    obtain ⟨-, -, b, n, l⟩ := (h.good _ (by rw [e]; simp)).back i g
    obtain ⟨rest, p, q⟩ := swap_blocks e b
    refine ⟨⟨n, p.trans ?_⟩, fun _ => Iff.rfl⟩
    exact (l.append_right rest).trans (.cons _ q.symm)
  | unknown => exact ⟨.refl _, fun _ => Iff.rfl⟩

/-- The map does nothing in a call, or it answers one. -/
theorem Did.map {call : Call} {reply : Reply} (d : Did c mem s call s' reply) :
    s'.map = s.map ∨ ∃ call, s'.map = ((maps c).step s.map call).1 := by
  cases d with
  | direct => exact .inr ⟨_, rfl⟩
  | gave o => exact o.step
  | back | unknown => exact .inl rfl

/-- The memory services that run keep every promise. -/
theorem services_kept (c : Core.MemoryMap.Sizes) : LeanBoot.MemoryMap.Promise (services c) := by
  have k := Core.MemoryMap.services_kept c
  exact {
    starts_empty := fun mem s h => by
      obtain ⟨h1, h2, -⟩ := h
      obtain ⟨k1, k2, k3⟩ := k.starts_empty mem s.map h1
      refine ⟨k1, ?_, k3⟩
      show s.map.blocks.filter _ ++ s.regions.flatMap _ = []
      rw [show s.map.blocks = [] from k2, h2]
      rfl
    own_kept := fun mem s p h o => by
      have h := always h
      obtain ⟨h1, h2, h3⟩ := k.own_kept mem s.map p h.map o
      refine ⟨h1, h2, fun call kind x => ?_⟩
      show Shows ((services c).step s call).1.map.map kind p
      rcases (step_did h call).map with e | ⟨call', e⟩ <;> rw [e]
      · exact x
      · exact h3 call' kind x
    fits := fun mem s h => k.fits mem s.map (always h).map
    entries_apart := fun mem s h => k.entries_apart mem s.map (always h).map
    covers_ram := fun mem s h => k.covers_ram mem s.map (always h).map
    handed_out_once := fun mem s call a h => by
      have h := always h
      have d := step_did h call
      generalize (services c).step s call = y at *
      obtain ⟨s', reply⟩ := y
      intro e
      cases e
      generalize hr : Reply.block a = reply at d
      cases d with
      | direct =>
        obtain ⟨h1, h2, h3⟩ := k.handed_out_once mem s.map call a h.map hr.symm
        exact ⟨h1, h2, fun x hx => ⟨fun l => (h3 x hx).1 (h.live l), (h3 x hx).2⟩⟩
      | gave o e g =>
        cases hr
        rename_i pre post r r' bytes
        have mem : r ∈ _ := e ▸ List.mem_append_right pre (List.mem_cons_self (l := post))
        have pos : 0 < max bytes 1 := by omega
        refine ⟨?_, pos, fun x hx => ?_⟩
        · have := (o.always.fresh mem g (x := a) ⟨Nat.le_refl _, by dsimp only; omega⟩).1
          have := (o.always.map.block (o.always.block r mem)).1
          simp only [Region.Holds] at *
          omega
        · obtain ⟨h1, h2⟩ := o.always.fresh mem g hx
          refine ⟨fun l => h2 ((o.live x).mpr l), ?_⟩
          exact (o.pool _ ((o.always.map.block (o.always.block r mem)).2.2.2 x h1)).symm
      | back | unknown => cases hr
    hands_over := fun mem s call h => (step_did (always h) call).hands_over (always h)
    pool_from_free := fun mem s call p h => by
      have h := always h
      have d := step_did h call
      generalize (services c).step s call = y at *
      obtain ⟨s', reply⟩ := y
      dsimp only at d ⊢
      cases d with
      | direct => exact k.pool_from_free mem s.map call p h.map
      | gave o => exact o.pool p
      | back | unknown => exact .inl
    kind_right := fun mem s call h => by
      have h := always h
      have d := step_did h call
      generalize (services c).step s call = y at *
      obtain ⟨s', reply⟩ := y
      have h' := d.always h
      refine ⟨fun a kind e w => ?_, fun x kind l l' => ?_⟩
      · dsimp only at e d h' ⊢
        cases d with
        | direct => exact (k.kind_right mem s.map call h.map).1 a kind e w
        | gave o e' g =>
          cases e
          cases w
          rename_i pre post r r' bytes
          have mem : r ∈ _ := e' ▸ List.mem_append_right pre (List.mem_cons_self (l := post))
          exact fun x hx => o.always.kind r mem x (o.always.fresh mem g hx).1
        | back | unknown => cases e
      · show Shows s.map.map kind _ → Shows s'.map.map kind _
        have l := h.live l
        have l' := h'.live l'
        rcases d.map with e | ⟨call', e⟩ <;> dsimp only at e l' ⊢ <;> rw [e] at l' ⊢
        · exact id
        · exact (k.kind_right mem s.map call' h.map).2 x kind l l'
    placed := fun mem s kind count a limit h => by
      have := k.placed mem s.map kind count a limit (always h).map
      constructor
      · have d := step_did (always h) (.allocatePages kind (.exactly limit) count)
        generalize (services c).step s _ = y at *
        obtain ⟨s', reply⟩ := y
        dsimp only at d ⊢
        cases d with
        | direct => exact this.1
      · have d := step_did (always h) (.allocatePages kind (.below limit) count)
        generalize (services c).step s _ = y at *
        obtain ⟨s', reply⟩ := y
        dsimp only at d ⊢
        cases d with
        | direct => exact this.2
    live_not_free := fun mem s h x l =>
      k.live_not_free mem s.map (always h).map x ((always h).live l)
    aligned := fun mem s call a h => by
      have h := always h
      have d := step_did h call
      generalize (services c).step s call = y at *
      obtain ⟨s', reply⟩ := y
      intro e
      dsimp only at e d
      cases d with
      | direct => exact k.aligned mem s.map call a h.map e
      | gave o e' g =>
        cases e
        rename_i pre post r r' bytes
        have mem : r ∈ _ := e' ▸ List.mem_append_right pre (List.mem_cons_self (l := post))
        obtain ⟨-, -, -, -, n, hn⟩ := (o.always.good r mem).give g
        have := (o.always.map.block (o.always.block r mem)).2.1
        dsimp only at this
        exact ⟨by omega, fun _ _ _ e => by cases e⟩
      | back | unknown => cases e
    stale_key := fun mem s key h e ne => by
      have d := step_did (always h) (.exit key)
      generalize (services c).step s _ = y at *
      obtain ⟨s', reply⟩ := y
      dsimp only at d
      have := k.stale_key mem s.map key (always h).map e ne
      generalize hc : Call.exit key = call at d
      cases d with
      | direct => cases hc; rw [this]; rfl
      | gave | back | unknown => cases hc
    ends_at_exit := fun mem s call h => by
      have h := always h
      have d := step_did h call
      generalize (services c).step s call = y at *
      obtain ⟨s', reply⟩ := y
      dsimp only at d ⊢
      show s'.map.ended = true ↔ s.map.ended = true ∨ _
      cases d with
      | direct => exact k.ends_at_exit mem s.map call h.map
      | gave o => simp [o.runs, o.ran]
      | back runs | unknown _ runs => simp [runs]
    ended_refuses := fun mem s call h => by
      have h := always h
      have d := step_did h call
      constructor
      · intro e
        show step (maps c).step s call = _
        unfold step State.direct
        rw [ite_eq_left (show s.map.ended = true from e),
          (k.ended_refuses mem s.map call h.map).1 e]
        rfl
      · intro e
        generalize (services c).step s call = y at *
        obtain ⟨s', reply⟩ := y
        dsimp only at d ⊢
        cases d with
        | direct => exact (k.ended_refuses mem s.map call h.map).2 e
        | gave | back | unknown => simp
    keys_grow := fun mem s call h => by
      show s.map.key ≤ ((services c).step s call).1.map.key ∧ (((services c).step s call).1.map.map ≠
        s.map.map → s.map.key < ((services c).step s call).1.map.key)
      rcases (step_did (always h) call).map with e | ⟨call', e⟩ <;> rw [e]
      · exact ⟨Nat.le_refl _, fun x => absurd rfl x⟩
      · exact k.keys_grow mem s.map call' (always h).map
    refused_unchanged := fun mem s call why h => by
      have h := always h
      have d := step_did h call
      generalize (services c).step s call = y at *
      obtain ⟨s', reply⟩ := y
      dsimp only at d ⊢
      intro e
      cases d with
      | direct => rw [k.refused_unchanged mem s.map call why h.map e]; rfl
      | gave | back => cases e
      | unknown => rfl
    frame_rule := fun mem s h => k.frame_rule mem s.map (always h).map
    gives_what_it_has := fun mem s kind first count h => by
      have := k.gives_what_it_has mem s.map kind first count (always h).map
      have d := step_did (always h) (.allocatePages kind .any count)
      generalize (services c).step s _ = y at *
      obtain ⟨s', reply⟩ := y
      dsimp only at d ⊢
      cases d with
      | direct => exact this }

end LeanBoot.Core.SmallBlocks

-- SPDX-License-Identifier: MIT
import Cada.Heap.Spec
import LeanBoot.MemoryMap.Spec

/-!
# Small blocks of the pool: what the two allocators do together

The memory map gives every block pages of its own, and an entry. A boot loader can keep a
thousand small blocks, and then the map is full. So a block of a page or less, of a kind that
holds data, comes from a *region*: one block of the map, in which Cada's proved heap finds room.
All other calls go to the map as they are.

* A region is taken from the map when no region of the kind has room. It stays until boot
  services end.
* If there is no region to be had, the map serves the small block too.
* A program does not know of regions. The address of one is a program's to free only if a block
  starts there, and then the block is freed and not the region.

The heap says which bytes of a region are given out, and rounds sizes up. What was asked for is
remembered here, for the promises only: the code has no use for it.
-/

namespace LeanBoot.Spec.SmallBlocks

open LeanBoot.MemoryMap

/-- The base-2 logarithm of the bytes of a region. -/
def order : Nat := 18

/-- The bytes of a region. -/
def size : Nat := 2 ^ order

/-- How many regions there can be. -/
def most : Nat := 8

/-- The most bytes of a small block: a page. -/
def small : Nat := 4096

/-- Every small block starts at a multiple of this many bytes. -/
def align : Nat := 64

/-- How the heap of a region is set up: over the bytes of the region, in slabs of one page, with
nothing set aside. The heap has 512 classes, and what is said of others does not matter. -/
structure Ours (c : Cada.Heap.Config) : Prop where
  /-- It covers the region, in pages of 4 KiB. -/
  region : c.region = ⟨12, [⟨0, order⟩]⟩
  /-- The region starts on a page. -/
  aligned : c.alignOrder = 12
  /-- Every slab is a page. -/
  slabs : ∀ i < Cada.Heap.classCount, c.slabOrder i = 12
  /-- Nothing is set aside. -/
  budgets : ∀ i < Cada.Heap.classCount, c.budget i = 0

/-- The heap of a region when it is taken. -/
def Begun (h : Cada.Heap.State) : Prop := ∃ c, Ours c ∧ Cada.Heap.start c = .ok h

/-- A region that was taken. -/
structure Region where
  /-- What its blocks are for. -/
  kind : Kind
  /-- Its address. -/
  base : Nat
  /-- Which of its bytes are given out. -/
  heap : Cada.Heap.State
  /-- Its blocks: their addresses, and the bytes that were asked for. -/
  blocks : List Span

/-- The address lies in the region. -/
def Region.Holds (r : Region) (address : Nat) : Prop :=
  r.base ≤ address ∧ address < r.base + size

instance (r : Region) (address : Nat) : Decidable (r.Holds address) := by
  unfold Region.Holds; infer_instance

/-- Gives out a block, if the region has room. -/
def Region.give (r : Region) (bytes : Nat) : Option (Nat × Region) :=
  match Cada.Heap.alloc r.heap bytes align with
  | .ok (span, heap) =>
    some (r.base + span.offset,
      { r with heap, blocks := ⟨r.base + span.offset, max bytes 1⟩ :: r.blocks })
  | .error _ => none

/-- Takes back the block at an address in the region, if one starts there. -/
def Region.back (r : Region) (address : Nat) : Option Region :=
  match Cada.Heap.free r.heap (address - r.base) with
  | .ok heap => some { r with heap, blocks := r.blocks.eraseP (·.start = address) }
  | .error _ => none

/-- What the memory services remember. -/
structure State where
  /-- The map. -/
  map : MemoryMap.State
  /-- The regions, in the order in which they were taken. -/
  regions : List Region
  /-- The heaps of regions that were not taken yet. -/
  idle : List Cada.Heap.State

/-- Whether small blocks of this kind come from regions. Code does not, since its pages can be
executed. The other kinds are rare, and an operating system may keep their memory, so they take no
more of it than they need. -/
def shares : Kind → Bool
  | .loaderData | .bootData | .reserved => true
  | _ => false

/-- Gives out a block of the first region of this kind that has room. -/
def giveFrom (kind : Kind) (bytes : Nat) : List Region → Option (Nat × List Region)
  | [] => none
  | r :: rest =>
    match if r.kind = kind then r.give bytes else none with
    | some (address, r) => some (address, r :: rest)
    | none => (giveFrom kind bytes rest).map fun (address, rest) => (address, r :: rest)

/-- Takes back a block from the region that holds its address. `none` if no region does. -/
def backTo (address : Nat) : List Region → Option (Option (List Region))
  | [] => none
  | r :: rest =>
    if r.Holds address then some ((r.back address).map (· :: rest))
    else (backTo address rest).map (·.map (r :: ·))

/-- The services on a map that answers calls as `onMap` does. -/
def State.direct (onMap : MemoryMap.State → Call → MemoryMap.State × Reply) (s : State)
    (call : Call) : State × Reply :=
  ({ s with map := (onMap s.map call).1 }, (onMap s.map call).2)

/-- Gives out a small block. -/
def State.small (onMap : MemoryMap.State → Call → MemoryMap.State × Reply) (s : State)
    (kind : Kind) (bytes : Nat) : State × Reply :=
  match giveFrom kind bytes s.regions with
  | some (address, regions) => ({ s with regions }, .block address)
  | none =>
    match s.idle with
    | [] => s.direct onMap (.allocatePool kind bytes)
    | heap :: idle =>
      match onMap s.map (.allocatePool kind size) with
      | (map, .block base) =>
        match Region.give ⟨kind, base, heap, []⟩ bytes with
        | some (address, r) => (⟨map, s.regions ++ [r], idle⟩, .block address)
        -- This never happens, as `Theorems` proves: a region that was just taken has room.
        | none => State.direct onMap ⟨map, s.regions ++ [⟨kind, base, heap, []⟩], idle⟩
            (.allocatePool kind bytes)
      | _ => s.direct onMap (.allocatePool kind bytes)

/-- One call. -/
def step (onMap : MemoryMap.State → Call → MemoryMap.State × Reply) (s : State) (call : Call) :
    State × Reply :=
  if s.map.ended then s.direct onMap call
  else match call with
    | .allocatePool kind bytes =>
      if shares kind ∧ bytes ≤ small then s.small onMap kind bytes else s.direct onMap call
    | .freePool address =>
      match backTo address s.regions with
      | none => s.direct onMap call
      | some none => (s, .refused .invalidParameter)
      | some (some regions) => ({ s with regions }, .done)
    | _ => s.direct onMap call

/-- The blocks of the pool: those of the map that are no regions, and those of the regions. -/
def State.blocks (s : State) : List Span :=
  s.map.blocks.filter (fun b => !s.regions.any (·.base = b.start)) ++ s.regions.flatMap (·.blocks)

end LeanBoot.Spec.SmallBlocks

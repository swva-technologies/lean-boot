-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# Memory map: what the core must answer

The map is a list of runs of pages, in order of address. A run is free, the firmware's
own, pages a program asked for, or one block of the pool. Runs that touch and are alike are
joined, so free memory that lies together is always one run.

**The pool.** Every block of `AllocatePool` gets pages of its own. This wastes the end of
the last page, and in return a block has no header that a program could overwrite, and one
program's block never shares a page with another's. The size a program asked for is kept in
the run, so a block is freed as a whole or not at all.

**Large kinds.** Memory of a kind that UEFI's 64 KiB rule names is given out in whole
64 KiB frames, and is freed only as it was asked for. `AllocatePages` shows such a run as
longer than what it handed out.

**Starting.** `add` takes each range of RAM the device tree gives, and `take` each range
that no program may have. Then `step` answers the calls.
-/

namespace LeanBoot.Spec.MemoryMap

open LeanBoot.MemoryMap

/-- Whose the pages of a run are. -/
inductive Owner where
  /-- Nobody's. -/
  | free
  /-- The firmware's: never given out. -/
  | own
  /-- A program's, from `AllocatePages`. -/
  | pages
  /-- A program's, as one block from `AllocatePool`. -/
  | block
  deriving DecidableEq, Repr

/-- Pages that lie together and are alike. -/
structure Run where
  /-- The number of the first page. -/
  first : Nat
  /-- How many pages. -/
  count : Nat
  /-- What they are for. -/
  kind : Kind
  /-- Whose they are. -/
  owner : Owner
  /-- For a block, the bytes asked for. For pages of a large kind, the pages asked for.
  Otherwise 0, and then the run may be joined to its neighbors and divided. -/
  asked : Nat
  deriving DecidableEq, Repr

/-- The page after the last. -/
def Run.stop (r : Run) : Nat := r.first + r.count

/-- What the memory services remember. -/
structure State where
  /-- The map, in order of address. -/
  runs : List Run
  /-- The map key. -/
  key : Nat
  /-- Whether boot services have ended. -/
  ended : Bool
  deriving DecidableEq, Repr

/-- How many runs the firmware keeps room for. -/
def entries : Nat := 1024

/-- Pages of 4 KiB in the 64-bit address space. -/
def pageLimit : Nat := 2 ^ 52

/-! ## Lists of runs -/

/-- Two runs, one after the other, that are one. -/
def joins (a b : Run) : Prop :=
  a.stop = b.first ∧ a.kind = b.kind ∧ a.owner = b.owner ∧ a.asked = 0 ∧ b.asked = 0

instance (a b : Run) : Decidable (joins a b) := by unfold joins; infer_instance

/-- Joins each run to the one before it where that can be done. -/
def tidyFrom (a : Run) : List Run → List Run
  | [] => [a]
  | b :: rest =>
    if joins a b then tidyFrom { a with count := a.count + b.count } rest
    else a :: tidyFrom b rest

/-- The same for a whole list. -/
def tidy : List Run → List Run
  | [] => []
  | a :: rest => tidyFrom a rest

/-- The last run that is `good`, with its place in the list. -/
def last (good : Run → Bool) : List Run → Option (Nat × Run)
  | [] => none
  | r :: rest => match last good rest with
    | some (i, x) => some (i + 1, x)
    | none => if good r then some (0, r) else none

/-- What is left of a run before `new`. -/
def before (r new : Run) : List Run :=
  if new.first = r.first then [] else [{ r with count := new.first - r.first }]

/-- What is left of a run after `new`. -/
def after (r new : Run) : List Run :=
  if new.stop = r.stop then [] else [{ r with first := new.stop, count := r.stop - new.stop }]

/-- Replaces part of run `r`, which is at place `i`, by `new`, if the map has room for
what is left of `r` on both sides. The key goes up. -/
def State.change (s : State) (room i : Nat) (r new : Run) (reply : Reply) : State × Reply :=
  if s.key + 1 < 2 ^ 64 ∧
      s.runs.length + (before r new).length + (after r new).length ≤ room then
    ({ s with
        runs := tidy (s.runs.take i ++ (before r new ++ new :: after r new) ++ s.runs.drop (i + 1))
        key := s.key + 1 }, reply)
  else (s, .refused .outOfResources)

/-! ## Finding room -/

/-- How many pages a kind is given out in: a 64 KiB frame for those the 64 KiB rule names. -/
def grain (kind : Kind) : Nat := if kind.namedByRule then 16 else 1

/-- The smallest multiple of `g` that is not below `n`. -/
def up (n g : Nat) : Nat := (n + (g - 1)) / g * g

/-- The first of `n` pages in run `r`, on a multiple of `g`, where the program wants them.
0 if there is no such place, since page 0 is never given out. Memory is given out from the
top down. -/
def spot (place : Place) (r : Run) (n g : Nat) : Nat :=
  match place with
  | .any => under r.stop
  | .below limit => under (min r.stop ((limit + 1) / 4096))
  | .exactly address =>
    let first := address / 4096
    if address % 4096 = 0 ∧ first % g = 0 ∧ r.first ≤ first ∧ first + n ≤ r.stop then first else 0
where
  /-- The highest place that ends at page `top` or before it. -/
  under (top : Nat) : Nat :=
    let first := (top - n) / g * g
    if n ≤ top ∧ r.first ≤ first then first else 0

/-- Why pages are refused if they are not free, or if there are not enough. -/
def missing : Place → Refusal
  | .exactly _ => .notFound
  | _ => .outOfResources

/-- The kinds a program may ask for. -/
def askable : Kind → Bool
  | .free => false
  | .custom number => 0x70000000 ≤ number ∧ number < 2 ^ 32
  | _ => true

/-- Gives out `n` pages. -/
def State.give (s : State) (room : Nat) (kind : Kind) (owner : Owner) (place : Place)
    (n asked : Nat) (failure : Refusal) : State × Reply :=
  let g := grain kind
  match last (fun r => r.owner = .free ∧ spot place r n g ≠ 0) s.runs with
  | none => (s, .refused failure)
  | some (i, r) =>
    let first := spot place r n g
    s.change room i r ⟨first, n, kind, owner, asked⟩ (.block (4096 * first))

/-- Makes part of a run free. -/
def State.free (s : State) (room i : Nat) (r : Run) (first count : Nat) : State × Reply :=
  s.change room i r ⟨first, count, .free, .free, 0⟩ .done

/-! ## The calls -/

/-- One call, in a map with room for so many entries. -/
def step (room : Nat) (s : State) (call : Call) : State × Reply :=
  if s.ended then (s, .refused .ended)
  else match call with
    | .allocatePages kind place count =>
      if askable kind ∧ count ≠ 0 then
        s.give room kind .pages place (up count (grain kind)) (if grain kind = 1 then 0 else count)
          (missing place)
      else (s, .refused .invalidParameter)
    | .allocatePool kind bytes =>
      if askable kind then
        let size := max bytes 1
        s.give room kind .block .any (up ((size - 1) / 4096 + 1) (grain kind)) size .outOfResources
      else (s, .refused .invalidParameter)
    | .freePages address count =>
      let first := address / 4096
      if address % 4096 = 0 ∧ count ≠ 0 then
        match last (fun r => r.owner = .pages ∧ r.first ≤ first ∧ first < r.stop) s.runs with
        | none => (s, .refused .notFound)
        | some (i, r) =>
          if r.asked = 0 then
            if first + count ≤ r.stop then s.free room i r first count
            else (s, .refused .notFound)
          else if first = r.first ∧ count = r.asked then s.free room i r r.first r.count
          else (s, .refused .invalidParameter)
      else (s, .refused .invalidParameter)
    | .freePool address =>
      match last (fun r => r.owner = .block ∧ 4096 * r.first = address) s.runs with
      | none => (s, .refused .invalidParameter)
      | some (i, r) => s.free room i r r.first r.count
    | .exit key =>
      if key = s.key then ({ s with ended := true }, .done)
      else (s, .refused .invalidParameter)

/-! ## Starting -/

/-- Before anything is known. -/
def fresh : State := ⟨[], 0, false⟩

/-- The whole pages inside a range of bytes. -/
def inside (range : Span) : Span :=
  ⟨(range.start + 4095) / 4096,
    (range.start + range.length) / 4096 - (range.start + 4095) / 4096⟩

/-- The pages a range of bytes touches. -/
def around (range : Span) : Span :=
  if range.length = 0 then ⟨0, 0⟩
  else ⟨range.start / 4096,
    (range.start + range.length + 4095) / 4096 - range.start / 4096⟩

/-- Where in the map a run from page `first` on belongs. -/
def slot (runs : List Run) (first : Nat) : Nat :=
  match last (fun r => r.first < first) runs with
  | none => 0
  | some (i, _) => i + 1

/-- Adds a range of RAM, as free memory. Ranges may touch. If they overlap, the tree makes no
sense and is refused. -/
def add (room : Nat) (s : State) (range : Span) : State × Reply :=
  let new : Run := ⟨(inside range).start, (inside range).length, .free, .free, 0⟩
  if new.count = 0 then (s, .done)
  else
    let i := slot s.runs new.first
    if pageLimit < new.stop ∨ (i ≠ 0 ∧ s.runs[i - 1]?.any (new.first < ·.stop)) ∨
        s.runs[i]?.any (·.first < new.stop) then (s, .refused .invalidParameter)
    else if s.key + 1 < 2 ^ 64 ∧ s.runs.length + 1 ≤ room then
      ({ s with runs := tidy (s.runs.take i ++ new :: s.runs.drop i), key := s.key + 1 }, .done)
    else (s, .refused .outOfResources)

/-- Takes what is still free from page `first` up to page `stop`, from the top down, in at
most so many runs. -/
def takeDown (room : Nat) (kind : Kind) (first : Nat) : (most stop : Nat) → State → State × Reply
  | 0, _, s => (s, .refused .outOfResources)
  | most + 1, stop, s =>
    match last (fun r => r.owner = .free ∧ first < stop ∧ r.first < stop ∧ first < r.stop)
        s.runs with
    | none => (s, .done)
    | some (i, r) =>
      let from_ := max r.first first
      match s.change room i r ⟨from_, min r.stop stop - from_, kind, .own, 0⟩ .done with
      | (s, .done) => takeDown room kind first most from_ s
      | refused => refused

/-- Takes a range of bytes for the firmware: every page of RAM that it touches. What was
taken before keeps its kind. The firmware has no runtime memory of its own yet, so it may
not take any. -/
def take (room : Nat) (s : State) (range : Span) (kind : Kind) : State × Reply :=
  if askable kind ∧ !kind.isRuntime then
    if range.length = 0 then (s, .done)
    else takeDown room kind (around range).start (room + 1)
      ((around range).start + (around range).length) s
  else (s, .refused .invalidParameter)

/-- Starting from nothing: every range of RAM, then every range that the firmware takes. It
is done if each of them was. -/
def setUp (add : State → Span → State × Reply) (take : State → Span → Kind → State × Reply)
    (rams : List Span) (takes : List (Span × Kind)) : State × Reply :=
  takes.foldl (fun x t => if x.2 = .done then take x.1 t.1 t.2 else x)
    (rams.foldl (fun x range => if x.2 = .done then add x.1 range else x) (fresh, .done))

/-! ## What others see -/

/-- `EFI_MEMORY_WB`, and `EFI_MEMORY_RUNTIME` for what stays the firmware's. -/
def attributes (kind : Kind) : Nat := if kind.isRuntime then 2 ^ 63 + 8 else 8

/-- An entry of the map. -/
def Run.entry (r : Run) : Entry := ⟨r.kind, ⟨r.first, r.count⟩, attributes r.kind⟩

/-- What `GetMemoryMap` shows. -/
def State.map (s : State) : List Entry := s.runs.map Run.entry

/-- The pages of a run that `AllocatePages` handed out. -/
def Run.Paged (r : Run) (p : Nat) : Prop :=
  r.owner = .pages ∧ r.first ≤ p ∧ p < r.stop ∧ (r.asked ≠ 0 → p < r.first + r.asked)

/-- The pages handed out by `AllocatePages`. -/
def State.Paged (s : State) (p : Nat) : Prop := ∃ r ∈ s.runs, r.Paged p

/-- The pages of the pool. -/
def State.Pool (s : State) (p : Nat) : Prop :=
  ∃ r ∈ s.runs, r.owner = .block ∧ r.first ≤ p ∧ p < r.stop

/-- The block a run is, if it is one. -/
def Run.block? (r : Run) : Option Span :=
  if r.owner = .block then some ⟨4096 * r.first, r.asked⟩ else none

/-- The blocks of the pool. -/
def State.blocks (s : State) : List Span := s.runs.filterMap Run.block?

end LeanBoot.Spec.MemoryMap

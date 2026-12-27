-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# Page mapping: what the core must answer

The state says how each page may be used, and which regions have a table of their own. A table
has 512 entries. The first covers all addresses there are, 2^27 pages. One region of 2^18 pages
has a table if something in it is not mapped alike, and so has one of 512 pages. There is only
so much room for tables, so which regions have one decides when a call is refused.

The calls come in stages. First all RAM is told, then what nobody may map, then the firmware is
placed. Only after that can devices be mapped and programs get memory.
-/

namespace LeanBoot.Spec.Mapping

open LeanBoot.Mapping

/-- How a page may be used. -/
inductive Access where
  /-- Not at all. -/
  | nothing
  /-- Read, written and executed. -/
  | open
  /-- Read and executed. -/
  | code
  /-- Read. -/
  | constants
  /-- Read and written. -/
  | data
  /-- As registers of a device. -/
  | device
  deriving DecidableEq, Repr

/-- What the processor allows, if the page is mapped. -/
def Access.rights : Access → Option Rights
  | .nothing => none
  | .open => some Use.open.rights
  | .code => some Use.code.rights
  | .constants => some Use.constants.rights
  | .data => some Use.data.rights
  | .device => some ⟨true, false, true⟩

/-- What the processor must find for an address in a page used like this. -/
def Access.shown (a : Access) (address : Nat) : Walk :=
  match a.rights with
  | none => .fault
  | some r => .found address r

/-- Whether the page is what is asked for. -/
def Access.meets (a : Access) (need : Need) : Bool :=
  match a.rights with
  | none => false
  | some r => need.met r

/-- The access of a program's pages with this use. -/
def access : Use → Access
  | .code => .code
  | .constants => .constants
  | .data => .data
  | .open => .open

/-- How far the calls have come. -/
inductive Stage where
  /-- RAM is being told. -/
  | telling
  /-- What nobody may map is being told. -/
  | hiding
  /-- The firmware is placed. -/
  | ready
  /-- Nothing more is done. -/
  | closed
  deriving DecidableEq, Repr

/-- Where the firmware's parts are, by page. Each part ends before the page where the next
begins: code, constants, data, the guard page, and data again. -/
structure Layout where
  /-- The first page, which is code. -/
  first : Nat
  /-- The first page of constants. -/
  constants : Nat
  /-- The first page of data. -/
  data : Nat
  /-- The guard page. -/
  guard : Nat
  /-- The first page after it. -/
  stack : Nat
  /-- The first page after the firmware. -/
  last : Nat
  deriving DecidableEq, Repr

/-- The first page that cannot be mapped. -/
def limit : Nat := 2 ^ 27

/-- The parts follow each other, below the limit. -/
def Layout.good (l : Layout) : Bool :=
  l.first < l.constants && l.constants ≤ l.data && l.data ≤ l.guard && l.guard ≤ l.stack &&
    l.stack ≤ l.last && l.last ≤ limit

/-- The state. -/
structure State where
  /-- How each page may be used. -/
  access : Nat → Access
  /-- The regions that have a table, besides the whole, in the order in which they got it: the
  first page, and the pages of each of the 512 parts. -/
  regions : List (Nat × Nat)
  /-- The pages that each told range of RAM touches: the first, and the first after them. -/
  ram : List (Nat × Nat)
  /-- How far the calls have come. -/
  stage : Stage
  /-- The firmware. -/
  layout : Layout

/-- The most ranges of RAM. -/
def ranges : Nat := 256

/-- How many tables the firmware keeps room for. -/
def tables : Nat := 128

/-- What a call answers, with the reason if it is refused. -/
inductive Answer where
  /-- It was done. -/
  | done
  /-- It comes at the wrong time. -/
  | order
  /-- The range is not one that can be mapped. -/
  | range
  /-- No table is left, or there are too many ranges of RAM. -/
  | full
  /-- The registers are too few or at an odd address. -/
  | unfit
  /-- The registers are in RAM. -/
  | inRam
  /-- The firmware is not all in RAM that may be used. -/
  | firmware
  /-- The device tree is not all in RAM that may be used, or is in the firmware. -/
  | tree
  deriving DecidableEq, Repr

/-- The answer in the words of the promises. -/
def Answer.reply : Answer → Reply
  | .done => .done
  | .full => .full
  | _ => .refused

/-- The pages that a range touches: the first, and the first after them. -/
def touched (start length : Nat) : Nat × Nat := (start / 4096, (start + length - 1) / 4096 + 1)

/-- The pages that are all in a range. -/
def inside (start length : Nat) : Nat × Nat := ((start + 4095) / 4096, (start + length) / 4096)

/-- Whether two ranges of pages share one. -/
def meet (a b : Nat × Nat) : Bool := a.1 < b.2 && b.1 < a.2

/-- Whether every page from `first` on, before `last`, passes a test. -/
def every (first last : Nat) (test : Nat → Bool) : Bool :=
  (List.range' first (last - first)).all test

/-- Gives a region a table, if it has none. Says whether it has one then. -/
def give (room : Nat) (regions : List (Nat × Nat)) (r : Nat × Nat) : List (Nat × Nat) × Bool :=
  if r ∈ regions then (regions, true)
  else if regions.length + 1 < room then (regions ++ [r], true)
  else (regions, false)

/-- Gives tables to the regions that an edge divides. -/
def cut (room : Nat) (regions : List (Nat × Nat)) (edge : Nat) : List (Nat × Nat) × Bool :=
  let large := (edge / 2 ^ 18 * 2 ^ 18, 512)
  let small := (edge / 512 * 512, 1)
  if edge % 2 ^ 18 = 0 then (regions, true)
  else if edge % 512 = 0 then give room regions large
  else
    let (regions, fits) := give room regions large
    if fits then give room regions small else (regions, false)

/-- The same for several edges, up to the first for which there is no room. -/
def cuts (room : Nat) (regions : List (Nat × Nat)) : List Nat → List (Nat × Nat) × Bool
  | [] => (regions, true)
  | edge :: edges =>
    let (regions, fits) := cut room regions edge
    if fits then cuts room regions edges else (regions, false)

/-- Gives the pages from `first` on, before `last`, another use. -/
def State.fill (s : State) (first last : Nat) (a : Access) : State :=
  { s with access := fun p => if first ≤ p ∧ p < last then a else s.access p }

/-- The same, if there is room for the tables that this takes. -/
def State.change (room : Nat) (s : State) (first last : Nat) (a : Access) : State × Answer :=
  if last ≤ first then (s, .done)
  else
    let (regions, fits) := cuts room s.regions [first, last]
    let s := { s with regions }
    if fits then (s.fill first last a, .done) else (s, .full)

/-- Whether registers are enough, and apart from the RAM told so far and the firmware. -/
def State.fit (s : State) (start length least align : Nat) : Answer :=
  if length = 0 ∨ length < least ∨ start % align ≠ 0 then .unfit
  else if 2 ^ 64 < start + length then .range
  else if meet (touched start length) (s.layout.first, s.layout.last) ||
      s.ram.any (meet (touched start length)) then .inRam
  else .done

/-- Whether pages can be a program's: memory, and not the firmware's. -/
def State.programs (s : State) (start pages : Nat) : Bool :=
  let first := start / 4096
  start % 4096 = 0 && pages ≠ 0 && first + pages ≤ limit &&
    !meet (first, first + pages) (s.layout.first, s.layout.last) &&
    every first (first + pages) fun p => (s.access p).meets .read

/-- A call, in the numbers that the core is given. -/
inductive Ask where
  /-- `Call.ram`. -/
  | ram (start length : Nat)
  /-- `Call.hide`. -/
  | hide (start length : Nat)
  /-- `Call.place`. -/
  | place (start length : Nat)
  /-- `Call.device`. -/
  | device (start length least align : Nat)
  /-- `Call.divide`, with a number of pages. -/
  | divide (start pages : Nat)
  /-- `Call.permit`, with a number of pages. -/
  | permit (start pages : Nat) (use : Use)

/-- Nothing is mapped yet. The words of the tables are at `base`, which must be the start of a
page in the first half of the addresses there are. -/
def fresh (base : Nat) (layout : Layout) : State :=
  ⟨fun _ => .nothing, [], [],
    if layout.good && base % 4096 = 0 && base ≤ 2 ^ 38 then .telling else .closed, layout⟩

/-- Places the firmware. -/
def State.place (room : Nat) (s : State) (start length : Nat) : State × Answer :=
  let l := s.layout
  let t := touched start length
  if s.stage = .ready ∨ s.stage = .closed then (s, .order)
  else if !every l.first l.last (s.access · = .data) then (s, .firmware)
  else if length = 0 ∨ 2 ^ 64 < start + length ∨ limit < t.2 then (s, .tree)
  else if meet t (l.first, l.last) || !every t.1 t.2 (s.access · = .data) then (s, .tree)
  else
    let (regions, fits) := cuts room s.regions
      [l.first, l.constants, l.data, l.guard, l.stack, l.last]
    let s := { s with regions }
    if fits then
      let s := s.fill l.first l.constants .code
      let s := s.fill l.constants l.data .constants
      let s := s.fill l.guard l.stack .nothing
      ({ s with stage := .ready }, .done)
    else (s, .full)

/-- One call, with room for so many tables. -/
def step (room : Nat) (s : State) : Ask → State × Answer
  | .ram start length =>
    let i := inside start length
    if length = 0 then (s, .done)
    else if 2 ^ 64 < start + length then (s, .range)
    else if ranges ≤ s.ram.length then ({ s with stage := .closed }, .full)
    else
      let s := { s with ram := s.ram ++ [touched start length] }
      if s.stage ≠ .telling then (s, .order)
      else if limit < i.2 then (s, .range)
      else s.change room i.1 i.2 .data
  | .hide start length =>
    let t := touched start length
    if length = 0 then (s, .done)
    else if 2 ^ 64 < start + length then (s, .range)
    else if s.stage = .ready ∨ s.stage = .closed then (s, .order)
    else { s with stage := .hiding }.change room t.1 (min t.2 limit) .nothing
  | .place start length => s.place room start length
  | .device start length least align =>
    let t := touched start length
    if s.stage ≠ .ready then (s, .order)
    else if s.fit start length least align ≠ .done then (s, s.fit start length least align)
    else if limit < t.2 then (s, .range)
    else s.change room t.1 t.2 .device
  | .divide start pages =>
    if s.stage ≠ .ready then (s, .order)
    else if !s.programs start pages then (s, .range)
    else
      let (regions, fits) := cuts room s.regions [start / 4096, start / 4096 + pages]
      ({ s with regions }, if fits then .done else .full)
  | .permit start pages use =>
    if s.stage ≠ .ready then (s, .order)
    else if !s.programs start pages then (s, .range)
    else s.change room (start / 4096) (start / 4096 + pages) (access use)

/-- Whether all of a range can be used in some way. -/
def State.usable (s : State) (start length : Nat) (need : Need) : Bool :=
  let t := touched start length
  length = 0 || start + length ≤ 2 ^ 64 && t.2 ≤ limit && every t.1 t.2 fun p =>
    (s.access p).meets need

/-- Whether a device's registers may be used before the tables are. -/
def State.apart (s : State) (start length least align : Nat) : Bool :=
  s.stage ≠ .closed && s.fit start length least align = .done

end LeanBoot.Spec.Mapping

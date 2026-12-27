-- SPDX-License-Identifier: MIT
import LeanBoot.SmallBlocks.Spec

/-!
Prints the lives of guests that ask for small blocks of memory, made from a fixed seed, with what
the specification answers to each call and a checksum of the map after it, as decimal numbers.
`src/blocks.rs` reads them. They compare the order in which the firmware calls its two allocators
with the one that is proved.
-/

open LeanBoot LeanBoot.MemoryMap LeanBoot.Spec.SmallBlocks

deriving instance Inhabited for Kind, Span

/-- The next number of a fixed sequence. -/
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- Random numbers, and the lines printed so far. -/
abbrev Make := StateM (UInt64 × Array String)

/-- A number below `bound`. -/
def below (bound : Nat) : Make Nat := do
  modify fun (s, l) => (next s, l)
  return ((← get).1 >>> 33).toNat % bound

/-- One of a list. -/
def oneOf (values : Array Nat) : Make Nat := return values[← below values.size]!

/-- Prints numbers. -/
def print (values : List Nat) : Make Unit :=
  modify fun (s, l) => (s, l.push (" ".intercalate (values.map toString)))

/-- How many entries the map has room for. -/
def room : Nat := 1024

/-- Where RAM starts. -/
def ram : Nat := 0x40000000

/-- The kinds that are asked for, with UEFI's numbers. -/
def kinds : List (Nat × Kind) :=
  [(0, .reserved), (1, .loaderCode), (2, .loaderData), (3, .bootCode), (4, .bootData),
   (5, .runtimeCode), (6, .runtimeData), (7, .free), (9, .acpiReclaim), (10, .acpiNvs)]

/-- The number of a kind. -/
def number (kind : Kind) : Nat := ((kinds.find? (·.2 = kind)).map (·.1)).getD 0

/-- A reply as the core gives it: a status and an address. -/
def reply : Reply → List Nat
  | .done => [0, 0]
  | .block a => [0, a]
  | .refused .invalidParameter => [1, 0]
  | .refused .outOfResources => [2, 0]
  | .refused .notFound => [3, 0]
  | .refused .ended => [4, 0]

/-- The regions, the key, the number of entries, and a checksum of what each of them shows. -/
def look (s : State) : List Nat :=
  let mix := fun (h : UInt64) (x : Nat) => ((h <<< 5 ||| h >>> 59) ^^^ x.toUInt64) * 0x517cc1b727220a95
  let sum := s.map.map.foldl (init := 0) fun h e =>
    [number e.kind, 4096 * e.pages.start, e.pages.length, e.attributes].foldl mix h
  [s.regions.length, s.map.key, s.map.map.length, sum.toNat]

/-- How many bytes to ask for. In some lives most blocks are large, so that regions fill up. -/
def someBytes (large : Bool) : Make Nat := do
  match ← below 12 with
  | 0 => oneOf #[0, 1, 4095, 4096, 4097, 2 ^ 64 - 1]
  | 1 => below 9000
  | 2 | 3 => below 4097
  | _ => if large then return 3000 + (← below 1097) else below 300

/-- A call, as its numbers and as the specification has it. -/
def someCall (large : Bool) (s : State) : Make (List Nat × Call) := do
  match ← below 24 with
  | 0 =>
    let (kind, k) := kinds[← below kinds.length]!
    let bytes ← someBytes large
    return ([6, kind, bytes], .allocatePool k bytes)
  | 1 =>
    let count := 1 + (← below 5)
    return ([4, 2, count], .allocatePages .loaderData .any count)
  | 2 =>
    -- The pages of a region are not a program's to free.
    let address := match s.regions[← below (s.regions.length + 1)]? with
      | some r => r.base
      | none => ram
    return ([5, address, 1], .freePages address 1)
  | 3 =>
    let address ← match s.regions[← below (s.regions.length + 1)]? with
      | some r => pure (r.base + 64 * (← below 4097) - 64 * (← below 2))
      | none => below (2 ^ 33)
    return ([7, address], .freePool address)
  | 4 | 5 | 6 | 7 | 8 | 9 =>
    let blocks := s.blocks
    if blocks.isEmpty then return ([7, ram], .freePool ram)
    let address := blocks[← below blocks.length]!.start + (if (← below 10) = 0 then 8 else 0)
    return ([7, address], .freePool address)
  | _ =>
    let kind ← oneOf #[0, 2, 2, 4, 4]
    let bytes ← someBytes large
    return ([6, kind, bytes], .allocatePool ((kinds.find? (·.1 = kind)).get!).2 bytes)

/-- One call, with what it answers. -/
def call (s : State) (words : List Nat) (c : Call) : Make State := do
  let (s', answer) := step (LeanBoot.Spec.MemoryMap.step room) s c
  print (words ++ reply answer ++ look s')
  return s'

/-- One life: its RAM, its calls, and a few more once boot services have ended. -/
def life (pages calls : Nat) (large : Bool) : Make Unit := do
  let config : Cada.Heap.Config := ⟨⟨12, [⟨0, order⟩]⟩, 12, fun _ => 12, fun _ => 0⟩
  let .ok heap := Cada.Heap.start config | return
  let (map, _) := LeanBoot.Spec.MemoryMap.add room LeanBoot.Spec.MemoryMap.fresh ⟨ram, 4096 * pages⟩
  let mut s : State := ⟨map, [], .replicate most heap⟩
  print [0, 4096 * pages]
  for _ in [0:calls] do
    let (words, c) ← someCall large s
    s ← call s words c
  s ← call s [8, s.map.key] (.exit s.map.key)
  for _ in [0:4] do
    let (words, c) ← someCall large s
    s ← call s words c
  print [9]

/-- Prints the lives. The RAM of the first is less than a region. -/
def main : IO Unit := do
  let mut tasks := #[]
  let mut seed : UInt64 := 20261227
  for (pages, calls, large) in
      [(40, 80, false), (300, 250, true), (700, 400, true), (2 ^ 18, 500, false), (2 ^ 18, 2400, true),
       (2 ^ 18, 300, false)] do
    seed := next seed
    let mine := seed
    tasks := tasks.push (Task.spawn fun _ => ((life pages calls large).run (mine, #[])).2.2)
  for task in tasks do
    for text in task.get do IO.println text
  IO.println "10"

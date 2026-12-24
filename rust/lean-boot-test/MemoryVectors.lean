-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.MemoryMap

/-!
Prints the lives of memory maps, made from a fixed seed, with what the specification answers
to each call and a checksum of the map after it, as decimal numbers. `src/memory.rs` reads
them.

Random numbers alone would seldom hit anything. So most addresses lie at the edges of what the
map holds, most counts are small, and most of what is freed was given out.
-/

open LeanBoot LeanBoot.MemoryMap LeanBoot.Spec.MemoryMap

deriving instance Inhabited for Kind, Owner, Run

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

/-- UEFI's numbers for the kinds. -/
def kinds : List (Nat × Kind) :=
  [(0, .reserved), (1, .loaderCode), (2, .loaderData), (3, .bootCode), (4, .bootData),
   (5, .runtimeCode), (6, .runtimeData), (7, .free), (9, .acpiReclaim), (10, .acpiNvs)]

/-- The kind with this number, if there is one. -/
def kindOf (n : Nat) : Option Kind :=
  if 0x70000000 ≤ n then some (.custom n) else (kinds.find? (·.1 = n)).map (·.2)

/-- The number of a kind. -/
def number : Kind → Nat
  | .custom n => n
  | kind => ((kinds.find? (·.2 = kind)).map (·.1)).getD 0

/-- A reply as the core gives it: a status and an address. -/
def reply : Reply → List Nat
  | .done => [0, 0]
  | .block a => [0, a]
  | .refused .invalidParameter => [1, 0]
  | .refused .outOfResources => [2, 0]
  | .refused .notFound => [3, 0]
  | .refused .ended => [4, 0]

/-- The key, the number of entries, and a checksum of what each of them shows. -/
def look (s : State) : List Nat :=
  let mix := fun (h : UInt64) (x : Nat) => ((h <<< 5 ||| h >>> 59) ^^^ x.toUInt64) * 0x517cc1b727220a95
  let sum := s.map.foldl (init := 0) fun h e =>
    [number e.kind, 4096 * e.pages.start, e.pages.length, e.attributes].foldl mix h
  [s.key, s.map.length, sum.toNat]

/-- A kind, seldom one that nobody may ask for. -/
def someKind : Make Nat := do
  match ← below 8 with
  | 0 => oneOf #[7, 8, 11, 0x6fffffff, 0x70000000, 0x80000001, 0xffffffff]
  | 1 | 2 => oneOf #[0, 5, 6, 10]
  | _ => oneOf #[1, 2, 2, 2, 3, 4, 9]

/-- An address at the edge of a run, or near one. -/
def someAddress (s : State) : Make Nat := do
  if s.runs.isEmpty ∨ (← below 12) = 0 then
    return (← below (2 ^ 31)) * 2 ^ (← below 34) % 2 ^ 64
  let r := s.runs[← below s.runs.length]!
  let up ← below (min r.count 40)
  let down ← below 20
  let page := if (← below 2) = 0 then r.first + up else r.stop - down
  let offset ← if (← below 8) = 0 then oneOf #[1, 8, 4095] else pure 0
  return (4096 * page + offset) % 2 ^ 64

/-- How many pages. -/
def someCount : Make Nat := do
  match ← below 20 with
  | 0 => oneOf #[0, 2 ^ 52 - 1, 2 ^ 52, 2 ^ 52 + 1, 2 ^ 64 - 1, 2 ^ 64 - 15]
  | 1 => below 3000
  | _ => return 1 + (← below 20)

/-- A call, as its numbers and as the specification has it. No call at all is one with a
number that means nothing. In a large map less is freed, so that it grows. -/
def someCall (large : Bool) (s : State) : Make (List Nat × Option Call) := do
  let owned := fun o => s.runs.filter (·.owner = o)
  match ← below (if large then 12 else 16) with
  | 0 | 1 | 2 | 3 | 4 =>
    let kind ← someKind
    let mode ← oneOf #[0, 0, 0, 1, 1, 2, 2, 2, 3, 0xffffffff]
    let address ← someAddress s
    let count ← someCount
    let place := match mode with
      | 0 => some Place.any
      | 1 => some (.below address)
      | 2 => some (.exactly address)
      | _ => none
    return ([4, kind, mode, address, count],
      return .allocatePages (← kindOf kind) (← place) count)
  | 5 | 6 | 7 | 8 =>
    let mine := owned .pages
    let (address, count) ← if mine.isEmpty ∨ (← below 8) = 0 then
        pure (← someAddress s, ← someCount)
      else do
        let r := mine[← below mine.length]!
        let whole := if r.asked = 0 then r.count else r.asked
        if (← below 2) = 0 then pure (4096 * r.first, whole)
        else do
          let skip ← below r.count
          pure (4096 * (r.first + skip), 1 + (← below (r.count - skip + (← below 2))))
    return ([5, address, count], some (.freePages address count))
  | 9 | 10 | 11 =>
    let kind ← someKind
    let bytes ← match ← below 10 with
      | 0 => oneOf #[0, 4096, 4097, 2 ^ 64 - 1, 2 ^ 64 - 4096]
      | 1 => below 300000
      | _ => below 9000
    return ([6, kind, bytes], return .allocatePool (← kindOf kind) bytes)
  | 12 | 13 | 14 =>
    let mine := owned .block
    let address ← if mine.isEmpty ∨ (← below 8) = 0 then someAddress s
      else pure (4096 * mine[← below mine.length]!.first)
    return ([7, address], some (.freePool address))
  | _ =>
    let key ← match ← below 24 with
      | 0 => pure s.key
      | 1 => below (2 ^ 31)
      | 2 => pure (s.key + 1)
      | _ => pure (s.key - 1 - (← below 3))
    return ([8, key], some (.exit key))

/-- Some calls on a map. Once boot services have ended, a few more. -/
partial def calls (room : Nat) : Nat → State → Make Unit
  | 0, _ => print [9]
  | n + 1, s => do
    let (words, call?) ← someCall (room = entries) s
    let (s', answer) := match call? with
      | some call => step room s call
      | none => (s, .refused (if s.ended then .ended else .invalidParameter))
    print (words ++ reply answer ++ look s')
    calls room (if s'.ended then min n 4 else n) s'

/-- A range of RAM after page `page`, with the page it ends at. -/
def someRam (page : Nat) : Make (Nat × Nat × Nat) := do
  let gap ← oneOf #[0, 0, 0, 1, 7, 16, 100]
  let pages ← oneOf #[1, 5, 16, 40, 200, 2000]
  let (a, b) := (← oneOf #[0, 0, 0, 1, 4095], ← oneOf #[0, 0, 0, 1, 4095])
  let start := 4096 * (page + gap) + a
  return (start, 4096 * pages + b - a, page + gap + pages)

/-- Sets a map up, and gives it unless a call is refused. -/
def begin (room : Nat) : Make (Option State) := do
  print [0, room]
  let mut s := fresh
  -- Sometimes the RAM starts at address 0, or ends where addresses do.
  let mut page ← oneOf #[0, 0x40000, 0x40000, 0x7fff8, 2 ^ 52 - 3000]
  for _ in [0:1 + (← below 3)] do
    let (start, length, stop) ← someRam page
    page := if (← below 40) = 0 then stop - 1 else stop
    let start := start % 2 ^ 64
    let (s', answer) := add room s ⟨start, length⟩
    print ([1, start, length] ++ reply answer)
    unless answer = .done do return none
    s := s'
  for _ in [0:← below 5] do
    let start ← someAddress s
    let length ← oneOf #[0, 1, 4096, 5000, 65536, 100000, 2 ^ 64 - 1 - start]
    let kind ← oneOf #[0, 3, 4, 4, 9, 2, 0x70000001, if (← below 20) = 0 then 6 else 4]
    let some k := kindOf kind | return none
    let (s', answer) := take room s ⟨start, length⟩ k
    print ([2, start, length, kind] ++ reply answer)
    unless answer = .done do return none
    s := s'
  print (3 :: look s)
  return some s

/-- One life. -/
def life : Make Unit := do
  let room ← oneOf #[3, 6, 24, 24, entries]
  if let some s ← begin room then
    calls room (if room = entries then 300 else 60) s

/-- Prints how many entries the firmware keeps room for, then the lives. -/
def main : IO Unit := do
  IO.println s!"{entries}"
  let mut tasks := #[]
  let mut seed : UInt64 := 20261224
  for _ in [0:240] do
    seed := next seed
    let mine := seed
    tasks := tasks.push (Task.spawn fun _ => (life.run (mine, #[])).2.2)
  for task in tasks do
    for text in task.get do IO.println text
  IO.println "10"

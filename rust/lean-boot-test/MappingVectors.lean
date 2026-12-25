-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Mapping

/-!
Prints the lives of page tables, made from a fixed seed, with what the specification answers to
each call and how some pages may be used after it, as decimal numbers. `src/mapping.rs` reads
them.

Most addresses are near an edge of something, so that most calls hit something.
-/

open LeanBoot LeanBoot.Mapping LeanBoot.Spec.Mapping

deriving instance Inhabited for Use, Need

/-- The next number of a fixed sequence. -/
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- Random numbers, and the lines printed so far. -/
abbrev Make := StateM (UInt64 × Array String)

/-- A number below `bound`. -/
def below (bound : Nat) : Make Nat := do
  modify fun (s, l) => (next s, l)
  return ((← get).1 >>> 33).toNat % bound

/-- Whether something with one chance in `n` happens. -/
def seldom (n : Nat) : Make Bool := return (← below n) = 0

/-- One of these. -/
def one {α : Type} [Inhabited α] (values : Array α) : Make α :=
  return values[← below values.size]!

/-- Prints numbers. -/
def print (values : List Nat) : Make Unit :=
  modify fun (s, l) => (s, l.push (" ".intercalate (values.map toString)))

/-- The number of an answer. -/
def answer : Answer → Nat
  | .done => 0
  | .order => 1
  | .range => 2
  | .full => 3
  | .unfit => 4
  | .inRam => 5
  | .firmware => 6
  | .tree => 7

/-- The number of a use. -/
def number : Access → Nat
  | .nothing => 0
  | .open => 1
  | .code => 2
  | .constants => 3
  | .data => 4
  | .device => 5

/-- What a life is made from. -/
structure Plan where
  /-- Pages that something begins or ends at. -/
  marks : Array Nat
  /-- The first page of the RAM. -/
  first : Nat
  /-- How many pages it has. -/
  pages : Nat

/-- A page near a mark, or anywhere in RAM. -/
def somePage (p : Plan) : Make Nat := do
  if ← seldom 3 then return p.first + (← below p.pages)
  return (← one p.marks) + (← below 5) - 2

/-- An address that a range can start at, and a length. Few are not made of whole pages. -/
def someRange (p : Plan) : Make (Nat × Nat) := do
  let page ← somePage p
  let pages ← one #[1, 1, 2, 3, 5, 17]
  let many ← below 520
  let pages := if ← seldom 40 then 512 + many else pages
  if ← seldom 6 then
    let (before, after) := (← below 4096, ← below 4096)
    return (page * 4096 + before, pages * 4096 + after)
  if ← seldom 40 then
    let odd := #[(page * 4096, 0), (0, 4096), (2 ^ 39 - 4096, 4096),
      (2 ^ 39 - 4096, 8192), (2 ^ 64 - 4096, 4096), (2 ^ 64 - 4096, 4097), (2 ^ 64 - 1, 2)]
    return ← one odd
  return (page * 4096, pages * 4096)

/-- A device's registers, and what is needed of them. -/
def someDevice (p : Plan) : Make (Nat × Nat × Nat × Nat) := do
  let (a, n) ← if ← seldom 3 then someRange p
    else pure ((← one #[0x8000, 0x8010, 0x9000, 0x100000]) * 4096,
      ← one #[0x14, 0x34, 4096, 65536])
  return (a, n, ← one #[0, 0x14, 0x34, 0x420], ← one #[4, 4096])

/-- A call of the specification, or a question to it: its numbers, the state after it and the
answer. -/
def make (s : State) (kind : Nat) (p : Plan) : Make (List Nat × State × Nat) := do
  let go := fun (words : List Nat) (ask : Ask) =>
    let (s, a) := step tables s ask
    (kind :: words, s, answer a)
  let (a, n) ← someRange p
  let page := a / 4096
  match kind with
  | 1 => return go [a, n] (.ram a n)
  | 2 => return go [a, n] (.hide a n)
  | 3 => return go [a, n] (.place a n)
  | 4 =>
    let (a, n, least, align) ← someDevice p
    return go [a, n, least, align] (.device a n least align)
  | 5 | 6 =>
    let start := if ← seldom 20 then a else page * 4096
    let odd ← one #[0, 2 ^ 27, 2 ^ 27 + 1, 2 ^ 52, 2 ^ 64 - 1]
    let count := if ← seldom 40 then odd else n / 4096
    if kind = 5 then return go [start, count] (.divide start count)
    let (code, use) ← one #[(1, Use.open), (2, .code), (3, .constants), (4, .data)]
    return go [start, count, code] (.permit start count use)
  | 7 =>
    let (a, n, least, align) ← someDevice p
    return ([7, a, n, least, align], s, if s.apart a n least align then 0 else 8)
  | _ =>
    let (code, need) ← one #[(0, Need.read), (1, .write), (2, .execute), (3, .data), (4, .open),
      (5, .device)]
    return ([8, a, n, code], s, if s.usable a n need then 0 else 8)

/-- Prints a call with its answer, how many tables there are, and how some pages may be used. -/
def show_ (p : Plan) (s : State) (words : List Nat) (a : Nat) : Make Unit := do
  let start := words[1]! / 4096
  let mut line := words ++ [a, s.regions.length + 1]
  for page in [start - 1, start, start + words[2]! / 4096, ← somePage p, ← somePage p] do
    let page := min page (limit - 1)
    line := line ++ [page, number (s.access page)]
  print line

/-- One life. Some have so much memory that the tables run out, and some have too many ranges. -/
def life (large many : Bool) : Make Unit := do
  let (shift, more) := (← below 600, ← below 600)
  let ram := (← one #[0x40000, 0x80000, 0]) + if ← seldom 3 then shift else 0
  let size ← one #[0x40000, 0x20000, 0x7fe00]
  let pages := if large then 2 ^ 25 else size + more
  let first := ram + (← one #[0x200, 0x4000, 0x3ff]) + (← below 3)
  let sizes ← (List.range 5).mapM fun _ => do return (← one #[1, 2, 16, 40, 200])
  let edge := fun k => first + (sizes.take k).sum
  let layout : Layout := ⟨first, edge 1, edge 2, edge 3, edge 4, edge 5⟩
  -- Now and then the parts are out of order, or the tables in a place where they cannot be.
  let layout := if ← seldom 25 then { layout with data := first } else layout
  let base ← if ← seldom 25 then one #[4097, 2 ^ 38 + 4096, 2 ^ 63] else pure (first * 4096)
  let tree := ram + 0x8000 + (← below 512)
  let p : Plan := ⟨#[layout.first, layout.constants, layout.guard, layout.last, tree, ram,
    ram + pages, ram + 0x10000, 0x40000, 0x80000, ram + 0x8200], ram, pages⟩
  print [0, base, layout.first, layout.constants, layout.data, layout.guard, layout.stack,
    layout.last]
  let mut s := fresh base layout
  -- What a guest does, with other calls between.
  let odd ← below 4096
  let odd := if ← seldom 3 then odd else 0
  let hole ← below 4000
  let stride ← one #[2, 1024]
  -- Sometimes the device tree is in a bad place. Another call has to place the firmware then.
  let bad ← one #[layout.first, ram + pages, ram + 0x10000 + hole, 2 ^ 27 - 1]
  let place := if ← seldom 8 then bad else tree
  let rest := fun k => Ask.ram ((2 ^ 26 + stride * k + 1) * 4096) 4096
  let begin_ := [Ask.ram (ram * 4096 + odd) (pages * 4096)] ++
    (if many then (List.range 258).map rest else []) ++
    [.hide ((ram + 0x10000 + hole) * 4096 + odd) 5000, .place (place * 4096) 70000,
      .device 0x9000000 4096 0x34 4, .device 0x8000000 65536 0x420 4096]
  for ask in begin_ do
    let (words, kind) := match ask with
      | .ram a n => ([1, a, n], 1)
      | .hide a n => ([2, a, n], 2)
      | .place a n => ([3, a, n], 3)
      | .device a n l k => ([4, a, n, l, k], 4)
      | _ => ([], 0)
    let (s', a) := step tables s ask
    s := s'
    show_ p s words (answer a)
    if kind < 3 && !many && (← seldom 2) then
      let (words, s', a) ← make s (← one #[kind, 7, 8]) p
      s := s'
      show_ p s words a
  for _ in [0:if large then 400 else 60] do
    let kind ← one (if large then #[5, 5, 6, 6, 8] else #[1, 2, 3, 4, 5, 5, 6, 6, 6, 7, 8, 8, 8])
    let (words, s', a) ← make s kind p
    s := s'
    show_ p s words a
  print [9]

/-- Prints how many tables the firmware keeps room for, then the lives. -/
def main : IO Unit := do
  IO.println s!"{tables}"
  let mut tasks := #[]
  let mut seed : UInt64 := 20261225
  for i in [0:120] do
    seed := next seed
    let mine := seed
    tasks := tasks.push (Task.spawn fun _ => ((life (i % 12 = 3) (i % 30 = 7)).run (mine, #[])).2.2)
  for task in tasks do
    for text in task.get do IO.println text
  IO.println "10"

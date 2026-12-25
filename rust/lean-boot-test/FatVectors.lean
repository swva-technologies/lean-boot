-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Fat

/-!
Prints FAT volumes, corrupted ones made from a fixed seed, and what the specification answers for
each, as decimal numbers. `src/volumes.rs` reads them.
-/

open LeanBoot LeanBoot.Spec.Fat

/-- A little-endian number of `count` bytes. -/
def little (count value : Nat) : List UInt8 :=
  (List.range count).map fun i => (value / 256 ^ i % 256).toUInt8

/-- An array as the specification sees it. -/
def view (a : Array UInt8) : Bytes := ⟨a.size, fun i => a.getD i 0⟩

/-- A volume: its first sector, its size, and its allocation table. -/
structure Volume where
  /-- The first sector. -/
  boot : Array UInt8
  /-- How many sectors there are. -/
  blocks : Nat
  /-- The table. -/
  table : Array UInt8
  deriving Inhabited

/-- The first sector of a volume with sectors of `size` bytes. -/
def boot (size each reserved root total wide fatSize flags : Nat) : Array UInt8 :=
  let small := total < 65536
  (List.replicate 11 0x90 ++ little 2 size ++ [each.toUInt8] ++ little 2 reserved ++ [2] ++
    little 2 root ++ little 2 (if small then total else 0) ++ [0xf8] ++
    little 2 (if wide = 1 then 0 else fatSize) ++ List.replicate 8 0 ++
    little 4 (if small then 0 else total) ++ little 4 (if wide = 1 then fatSize else 7) ++
    little 2 flags ++ little 2 0 ++ little 4 2 ++ List.replicate (510 - 48) 0 ++ [0x55, 0xaa] ++
    List.replicate (size - 512) 0).toArray

/-- The next number of a fixed sequence. -/
def random (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A number below `bound`. -/
def below (bound : Nat) : StateM UInt64 Nat := do
  modify random
  return ((← get) >>> 33).toNat % bound

/-- One of a list. -/
def oneOf (values : Array Nat) : StateM UInt64 Nat := return values[← below values.size]!

/-- A table for so many clusters. Most entries name the next cluster, and some another one, an
end, or no cluster. -/
def someTable (bits clusters bytes : Nat) : StateM UInt64 (Array UInt8) := do
  let mut values := #[0xff8, 0xfff]
  let top := 2 ^ min bits 28
  for c in [2:clusters + 2] do
    let value ← match ← below 60 with
      | 0 => pure (top - 1 - (← below 16))
      | 1 => below top
      | 2 | 3 | 4 | 5 => pure (2 + (← below clusters))
      | _ => pure (c + 1)
    values := values.push (if bits = 32 then value + 0xa0000000 else value)
  let mut out := Array.replicate bytes 0
  for (value, c) in values.toList.zipIdx do
    if bits = 12 then
      let at_ := c * 3 / 2
      let shifted := if c % 2 = 1 then value * 16 + (out[at_]!).toNat else value
      out := (out.set! at_ shifted.toUInt8).set! (at_ + 1) (shifted / 256).toUInt8
    else
      for (b, j) in (little (bits / 8) value).zipIdx do out := out.set! (c * (bits / 8) + j) b
  return out

/-- The volumes. -/
def volumes : Array Volume := (StateT.run (s := (20261227 : UInt64)) (m := Id) do
  let a ← someTable 12 2000 3072
  let b ← someTable 16 5000 10240
  let c ← someTable 32 3000 12288
  let d ← someTable 32 2500 12288
  return #[
    ⟨boot 512 1 1 224 2027 0 6 0, 2027, a⟩,
    ⟨boot 512 4 4 512 20076 0 20 0, 20100, b⟩,
    ⟨boot 1024 8 32 0 24056 1 12 0, 24056, c⟩,
    -- The second table is the one in use, and there is one more sector than clusters take.
    ⟨boot 4096 64 32 0 160039 1 3 0x81, 160039, d⟩]).1

/-- New values for some bytes near these places. -/
def someChanges (a : Array UInt8) (places : Array Nat) (most : Nat) :
    StateM UInt64 (List (Nat × Nat)) := do
  let mut changes := []
  for _ in [0:← below (most + 1)] do
    let at_ := (← oneOf places) + (← oneOf #[0, 0, 1, 1, 2, 3])
    let old := (a.getD at_ 0).toNat
    let value ← match ← below 5 with
      | 0 => below 256
      | 1 => pure ((old + 1) % 256)
      | 2 => pure ((old + 255) % 256)
      | 3 => pure (old ^^^ 2 ^ (← below 8))
      | _ => oneOf #[0, 1, 2, 128, 255]
    if at_ < a.size then changes := (at_, value) :: changes
  return changes

/-- The changes made. -/
def change (a : Array UInt8) (changes : List (Nat × Nat)) : Array UInt8 :=
  changes.foldl (fun b (i, v) => b.setIfInBounds i v.toUInt8) a

/-- A line of numbers. -/
def line (values : List Nat) : String := " ".intercalate (values.map toString)

/-- Some changes, as numbers. -/
def told (changes : List (Nat × Nat)) : List Nat :=
  changes.length :: changes.flatMap fun (i, v) => [i, v]

/-- A first sector: which volume's, its changes, how many blocks there are, and the answer. -/
def openCase : StateM UInt64 (List Nat) := do
  let which ← below volumes.size
  let v := volumes[which]!
  let c ← someChanges v.boot #[11, 13, 14, 16, 17, 19, 22, 32, 36, 40, 44, 510] 2
  let blocks := v.blocks + (← oneOf #[0, 0, 0, 0, 1, 2 ^ 40]) - (← oneOf #[0, 0, 0, 0, 1, 100000])
  let answer := match opened blocks (view (change v.boot c)) with
    | none => [1]
    | some g => [0, g.bits, g.sector, g.cluster, g.rootStart, g.rootSectors, g.clusters, g.root]
  return [1, which] ++ told c ++ [blocks] ++ answer

/-- What a caller reads that goes on until there is no more, and how far it gets. -/
def reads (g : Geometry) (table : Array UInt8) : (most : Nat) → Nat → Walk → List Nat
  | 0, _, _ => [4]
  | most + 1, held, k =>
    let first := (held * window)
    let part := view (table.extract first (first + window))
    match g.follow held (if held = 2 ^ 64 - 1 then ⟨0, fun _ => 0⟩ else part) links k with
    | .run r go => [0, r.sector, r.count, r.skip, r.bytes] ++ reads g table most held go
    | .table n f c go => [1, n, f, c] ++ reads g table most n go
    | .finished at_ => [2, at_.cluster, at_.index]
    | .refused => [3]

/-- A file or a directory: the volume, changes of its table, what is asked, and the answers. -/
def walkCase : StateM UInt64 (List Nat) := do
  let which ← below volumes.size
  let v := volumes[which]!
  match opened v.blocks (view v.boot) with
  | none => return [9]
  | some g =>
    let first ← match ← below 20 with
      | 0 => oneOf #[0, 1, g.clusters + 1, g.clusters + 2, 2 ^ 32 + 5]
      | _ => pure (2 + (← below g.clusters))
    let c ← someChanges v.table ((Array.range 12).map fun i => (first % g.clusters + i) * g.bits / 8) 2
    let table := change v.table c
    let start := [2, which] ++ told c
    if (← below 4) = 0 then
      return start ++ [1, first] ++ reads g table 4000 (2 ^ 64 - 1) (directory first)
    let size ← match ← below 6 with
      | 0 => oneOf #[0, 1, g.sector, g.cluster, g.cluster + 1, 2 ^ 32 - 1, 2 ^ 32 + 9]
      | _ => below (40 * g.cluster)
    let offset ← match ← below 4 with
      | 0 => pure 0
      | 1 => oneOf #[1, g.sector, g.cluster - 1, g.cluster, size, size - 1, 2 ^ 64 - 1]
      | _ => below (size + 1)
    let length ← match ← below 4 with
      | 0 => oneOf #[0, 1, 2 ^ 64 - 1, g.cluster]
      | _ => below (size + 1)
    let index ← match ← below 3 with
      | 0 => below 8
      | _ => pure 0
    let cluster ← if index = 0 then pure first else pure (2 + (← below g.clusters))
    return start ++ [0, first, size, index, cluster, offset, length] ++
      reads g table 4000 (2 ^ 64 - 1) (g.file first size index cluster offset length)

/-- Prints the volumes, then the cases. -/
def main : IO Unit := do
  for v in volumes do
    for a in [v.boot, v.table] do IO.println (line (a.size :: a.toList.map (·.toNat)))
  let mut tasks := #[]
  for i in [0:40] do
    let mine : UInt64 := 20261228 + i.toUInt64 * 0x9e3779b97f4a7c15
    tasks := tasks.push (Task.spawn fun _ => Id.run do
      let mut s := random mine
      let mut lines := #[]
      for j in [0:100] do
        let (l, s') := (if j % 2 = 0 then openCase else walkCase).run s
        s := s'
        lines := lines.push (line l)
      return lines)
  for task in tasks do
    for text in task.get do IO.println text
  IO.println "0"

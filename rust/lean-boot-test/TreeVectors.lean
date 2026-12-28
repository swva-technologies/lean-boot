-- SPDX-License-Identifier: MIT
import LeanBoot.DeviceTree.Spec

/-!
Prints device trees, corrupted ones made from a fixed seed, and what the specification
answers for each, as decimal numbers. `src/replay.rs` reads them.
-/

open LeanBoot LeanBoot.Spec.DeviceTree

/-- Part of a tree. -/
inductive Item where
  /-- A property. -/
  | prop (name : String) (value : List UInt8)
  /-- A node. -/
  | node (name : String) (items : List Item)
  /-- A token that means nothing. -/
  | nothing

/-- A big-endian number of `count` bytes. -/
def big (count value : Nat) : List UInt8 :=
  (List.range count).reverse.map fun i => (value / 256 ^ i % 256).toUInt8

/-- Numbers of 32 bits. -/
def cells (values : List Nat) : List UInt8 := values.flatMap (big 4)

/-- Numbers of 64 bits. -/
def wide (values : List Nat) : List UInt8 := values.flatMap (big 8)

/-- Texts, each with its closing zero. -/
def texts (values : List String) : List UInt8 := values.flatMap closed

/-- Zeros up to a multiple of 4. -/
def pad (bytes : List UInt8) : List UInt8 :=
  bytes ++ List.replicate ((4 - bytes.length % 4) % 4) 0

/-- The structure block of some items, and the strings block, which grows by each name that
is not in it. -/
partial def flatten (strings : List UInt8) : List Item → List UInt8 × List UInt8
  | [] => ([], strings)
  | item :: items =>
    let (first, strings) := match item with
      | .nothing => (big 4 4, strings)
      | .prop name value =>
        let text := closed name
        let known := (List.range strings.length).find? fun i =>
          (strings.drop i).take text.length == text && (i == 0 || strings.getD (i - 1) 1 == 0)
        let strings' := if known.isSome then strings else strings ++ text
        (big 4 3 ++ big 4 value.length ++ big 4 (known.getD strings.length) ++ pad value, strings')
      | .node name items =>
        let (inner, strings) := flatten strings items
        (big 4 1 ++ pad (closed name) ++ inner ++ big 4 2, strings)
    let (rest, strings) := flatten strings items
    (first ++ rest, strings)

/-- A whole tree. -/
def tree (reserved : List Nat) (root : Item) : Array UInt8 :=
  let (structure_, strings) := flatten [] [root]
  let reserved := wide (reserved ++ [0, 0])
  let at_ := 40 + reserved.length
  let structure_ := structure_ ++ big 4 9
  let total := at_ + structure_.length + strings.length
  (cells [0xd00dfeed, total, at_, at_ + structure_.length, 40, 17, 16, 0, strings.length,
    structure_.length] ++ reserved ++ structure_ ++ strings).toArray

/-- A virtio device. -/
def virtio (i : Nat) (more : List Item) : Item :=
  .node s!"virtio_mmio@{i}" ([.prop "compatible" (texts ["virtio,mmio"]),
    .prop "reg" (wide [0xa000000 + 512 * i, 512]), .prop "interrupts" (cells [0, 16 + i, 1])] ++ more)

/-- The names of the interrupt controller and the timer, as QEMU's `virt` board gives them. -/
def common : List Item :=
  [.node "psci" [.prop "method" (texts ["hvc"]),
     .prop "compatible" (texts ["arm,psci-1.0", "arm,psci-0.2", "arm,psci"])],
   .node "timer" [.prop "interrupts" (cells [1, 13, 0x104, 1, 14, 0x104, 1, 11, 0x104, 1, 10, 0x104]),
     .prop "always-on" [], .prop "compatible" (texts ["arm,armv8-timer", "arm,armv7-timer"])],
   .node "cpus" [.prop "#address-cells" (cells [1]), .prop "#size-cells" (cells [0]),
     .node "cpu@0" [.prop "reg" (cells [0]), .prop "device_type" (texts ["cpu"])]]]

/-- Trees in the format. -/
def trees : List (Array UInt8) :=
  -- Like QEMU's `virt` board, with a pool.
  [tree [0x48000000, 0x10000] (.node "" ([
     .prop "#size-cells" (cells [2]), .prop "#address-cells" (cells [2]),
     .prop "compatible" (texts ["linux,dummy-virt"]),
     .node "reserved-memory" [.prop "#address-cells" (cells [2]), .prop "#size-cells" (cells [2]),
       .prop "ranges" [],
       .node "pool@50000000" [.prop "compatible" (texts ["restricted-dma-pool"]),
         .prop "reg" (wide [0x50000000, 0x400000]), .prop "phandle" (cells [7])],
       .node "secret@60000000" [.prop "no-map" [], .prop "reg" (wide [0x60000000, 0x1000])],
       .node "other@61000000" [.prop "reg" (wide [0x61000000, 0x1000, 0x62000000, 0x2000])]],
     .node "memory@40000000" [.prop "reg" (wide [0x40000000, 0x40000000]),
       .prop "device_type" (texts ["memory"])]] ++ common ++
     [.node "intc@8000000" [.prop "phandle" (cells [0x8002]),
       .prop "reg" (wide [0x8000000, 0x10000, 0x8010000, 0x10000]),
       .prop "compatible" (texts ["arm,cortex-a15-gic"]),
       .prop "#address-cells" (cells [2]), .prop "#size-cells" (cells [2]),
       .node "v2m@8020000" [.prop "reg" (wide [0x8020000, 0x1000])]],
      .node "pl011@9000000" [.prop "reg" (wide [0x9000000, 0x1000]),
        .prop "interrupts" (cells [0, 1, 4]), .prop "compatible" (texts ["arm,pl011", "arm,primecell"])],
      .node "pl031@9010000" [.prop "reg" (wide [0x9010000, 0x1000]),
        .prop "interrupts" (cells [0, 2, 4]), .prop "compatible" (texts ["arm,pl031", "arm,primecell"])],
      virtio 0 [.prop "memory-region" (cells [7])], virtio 1 [.prop "dma-coherent" []],
      virtio 2 [.prop "status" (texts ["disabled"])], virtio 3 [.prop "status" (texts ["okay"])],
      .node "chosen" [.prop "stdout-path" (texts ["/pl011@9000000"])]])),
   -- One cell for each number, two ranges of RAM, `smc`, and names that almost match.
   tree [] (.node "" ([.nothing, .prop "#address-cells" (cells [1]), .prop "#size-cells" (cells [1]),
     .node "memory" [.nothing, .prop "device_type" (texts ["memory"]),
       .prop "reg" (cells [0x80000000, 0x10000000, 0xc0000000, 0x8000000, 0, 0])],
     .node "memoryish" [.prop "device_type" (texts ["memoryish"]), .prop "reg" (cells [1, 2])],
     .node "psci" [.prop "compatible" (texts ["arm,psci-1.1", "arm,psci-1.0"]),
       .prop "method" (texts ["smc"])],
     .nothing,
     .node "gic" [.prop "compatible" (texts ["arm,gic-400"]), .prop "status" (texts ["ok"]),
       .prop "reg" (cells [0x1000, 0x1000, 0x2000, 0x2000, 0x4000, 0x2000])],
     .node "reserved-memory" [.node "a" [.prop "reg" (wide [0x1000] ++ cells [16])]]])),
   -- Nothing but a root.
   tree [1, 2, 3, 4] (.node "" []),
   -- Windows, with one cell and two for the addresses that devices see, some of them elsewhere.
   tree [0x40000000, 0x4600000] (.node "" [.prop "#address-cells" (cells [2]),
     .prop "#size-cells" (cells [2]),
     .node "window" [.prop "compatible" (texts ["simple-bus"]), .prop "phandle" (cells [5]),
       .prop "#address-cells" (cells [2]), .prop "#size-cells" (cells [2]),
       .prop "#interconnect-cells" (cells [0]),
       .prop "dma-ranges" (wide [0x40000000, 0x40000000, 0x4600000, 0, 0x80000000, 0x1000,
         0x90000000, 0x90000000, 0x2000])],
     .node "narrow" [.prop "phandle" (cells [6]), .prop "#address-cells" (cells [1]),
       .prop "dma-ranges" (cells [0x50000000, 0, 0x50000000, 0x1000, 0, 1, 0, 0x1000])],
     .node "unnamed" [.prop "dma-ranges" (wide [0, 0]  ++ cells [1])],
     .node "bus" [.prop "phandle" (cells [8]), .prop "#address-cells" (cells [3]),
       .prop "dma-ranges" (cells [1])],
     virtio 0 [.prop "interconnects" (cells [5]), .prop "interconnect-names" (texts ["dma-mem"])],
     virtio 1 [.prop "interconnects" (cells [6, 9]),
       .prop "interconnect-names" (texts ["dma-mem", "other"])],
     virtio 2 [.prop "interconnects" (cells [5]), .prop "interconnect-names" (texts ["dma-mem"]),
       .prop "memory-region" (cells [7])],
     virtio 3 [.prop "interconnects" (cells [5])]]),
   -- Reserved nodes: virtio devices with a pool, a window, and neither, and others.
   tree [] (.node "" [.prop "#address-cells" (cells [2]), .prop "#size-cells" (cells [2]),
     .node "reserved-memory" [.prop "#address-cells" (cells [2]), .prop "#size-cells" (cells [2]),
       .node "pool" [.prop "compatible" (texts ["restricted-dma-pool"]), .prop "phandle" (cells [7]),
         .prop "reg" (wide [0x50000000, 0x20000])],
       .node "unused" [.prop "status" (texts ["reserved"]), .prop "reg" (wide [0x51000000, 0x20000])]],
     virtio 0 [.prop "status" (texts ["reserved"]), .prop "memory-region" (cells [7])],
     .node "bare" [.prop "status" (texts ["reserved"]), .prop "compatible" (texts ["virtio,mmio"]),
       .prop "reg" (wide [0xa001000, 512, 0xa002000, 512])],
     virtio 2 [.prop "status" (texts ["reserved"]), .prop "interconnects" (cells [5]),
       .prop "interconnect-names" (texts ["dma-mem"])],
     .node "pl011" [.prop "status" (texts ["reserved"]), .prop "compatible" (texts ["arm,pl011"]),
       .prop "reg" (wide [0x9000000, 0x1000])],
     .node "bus" [.prop "status" (texts ["reserved"]), .prop "phandle" (cells [5]),
       .prop "dma-ranges" (wide [0, 0, 1])],
     .node "memory" [.prop "status" (texts ["reserved"]), .prop "device_type" (texts ["memory"]),
       .prop "compatible" (texts ["virtio,mmio"]), .prop "reg" (wide [0, 4096])],
     virtio 5 [.prop "status" (texts ["fail"])]])]

/-- The next number of a fixed sequence. -/
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A number below `bound`. -/
def below (bound : Nat) : StateM UInt64 Nat := do
  modify next
  return ((← get) >>> 33).toNat % bound

/-- One of a list. -/
def oneOf (values : Array Nat) : StateM UInt64 Nat := return values[← below values.size]!

/-- A corrupted tree: which, how many of its bytes and words there are, and new bytes. -/
structure Case where
  /-- The tree. -/
  tree : Nat
  /-- Its length, or fewer. -/
  size : Nat
  /-- The findings there is room for. -/
  room : Nat
  /-- The bytes that change, in order. -/
  changes : List (Nat × Nat)

/-- Makes a case. Half the changes hit the header, a token, a length or a name's offset,
since a random byte elsewhere seldom matters. -/
def makeCase (trees : Array (Array UInt8)) : StateM UInt64 Case := do
  let which ← oneOf #[0, 0, 0, 0, 0, 1, 1, 2, 3, 3, 3, 4, 4, 4]
  let bytes := trees[which]!
  let mut size := bytes.size
  if (← below 10) = 0 then size ← below (bytes.size + 1)
  let mut room := 24
  if (← below 10) = 0 then room ← below 20
  let mut changes := []
  for _ in [0:1 + (← below 3)] do
    let word := 4 * (← below (bytes.size / 4))
    let at_ ← match ← below 6 with
      | 0 => below 40
      | 1 | 2 => pure (word + 3)
      | _ => below bytes.size
    let old := (bytes.getD at_ 0).toNat
    let value ← match ← below 3 with
      | 0 => below 256
      | 1 => return Case.mk which size room ((at_, (old + 1) % 256) :: changes)
      | _ => oneOf #[0, 1, 2, 3, 4, 9, 47, 64, 128, 255]
    changes := (at_, value) :: changes
  return ⟨which, size, room, changes⟩

/-- An answer in words, as the core writes it. -/
def numbers : Answer → List Nat
  | .error .malformed => [1]
  | .error .full => [2]
  | .ok found => 0 :: found.length :: found.flatMap fun f =>
      [kind f.kind, f.name.start, f.name.length, f.range.start, f.range.length, f.interrupt,
        f.flag.toNat, f.link]
where
  /-- The number of a kind. -/
  kind : Kind → Nat
    | .memory => 1
    | .reserved => 2
    | .unmapped => 3
    | .pool => 4
    | .distributor => 5
    | .cpuInterface => 6
    | .timer => 7
    | .psci => 8
    | .virtio => 9
    | .uart => 10
    | .clock => 11
    | .window => 12
    | .kept => 13

/-- The specification's answer for some bytes. -/
def answer (bytes : Array UInt8) (size room : Nat) : List Nat :=
  let t : Bytes := ⟨size, fun i => if i < size then bytes.getD i 0 else 0⟩
  numbers (read t room)

/-- A line of numbers. -/
def line (values : List Nat) : String := " ".intercalate (values.map toString)

/-- Prints the trees with their answers, then the cases. An answer of 3 stands for that of
the tree as it was. -/
def main : IO Unit := do
  let trees := trees.toArray
  let whole := trees.map fun t => answer t t.size 24
  IO.println (line [trees.size])
  for (t, a) in trees.zip whole do
    IO.println (line (t.size :: t.toList.map (·.toNat)))
    IO.println (line a)
  let mut seed : UInt64 := 20261224
  let mut cases := #[]
  for _ in [0:4000] do
    let (c, s) := (makeCase trees).run seed
    seed := s
    cases := cases.push c
  -- Each group of cases is answered by a thread of its own.
  let groups := (List.range 40).map fun g => cases.extract (100 * g) (100 * g + 100)
  let tasks := groups.map fun group => Task.spawn fun _ => group.map fun c =>
    let bytes := c.changes.foldl (fun b (i, v) => b.setIfInBounds i v.toUInt8) trees[c.tree]!
    let first : Bytes := ⟨8, fun i => bytes.getD i 0⟩
    let a := answer bytes c.size c.room
    let a := if a = whole[c.tree]! then [3] else a
    line ([c.tree, c.size, c.room, c.changes.length] ++ c.changes.flatMap (fun (i, v) => [i, v]) ++
      [(size? first).getD 0] ++ a)
  IO.println (line [cases.size])
  for task in tasks do
    for text in task.get do IO.println text

-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# What the device tree reader answers

The format is chapter 5 of the Devicetree Specification, release 0.4, and the meaning
of each property is its chapters 2 and 3. The reader makes one pass over the
tree and answers with everything the firmware needs from it, as a list of findings.

**What it looks at.** Children of the root, and children of `/reserved-memory`. A
device deeper in the tree would need its addresses translated, and is passed over.
`docs/PLATFORM_CONTRACT.md` names the nodes and properties.

**What it refuses.** A tree that is not in the format, or a node it would use with a
property it cannot use, refuses the whole tree. Nothing is guessed.
What follows the root node is not read.
-/

namespace LeanBoot.Spec.DeviceTree

/-! ## Answers -/

/-- What a finding is about. -/
inductive Kind where
  /-- A range of RAM. -/
  | memory
  /-- A range that is never handed out. -/
  | reserved
  /-- The same, and the operating system must not map it (`no-map`). -/
  | unmapped
  /-- A `restricted-dma-pool`. -/
  | pool
  /-- The registers of a GICv2's distributor. -/
  | distributor
  /-- The registers of a GICv2's CPU interface. -/
  | cpuInterface
  /-- The virtual timer, by its interrupt. -/
  | timer
  /-- How PSCI is called. -/
  | psci
  /-- A virtio device's registers. -/
  | virtio
  /-- A PL011's registers. -/
  | uart
  /-- A PL031's registers. -/
  | clock
  /-- A range of RAM that some devices are limited to: a DMA window. -/
  | window
  /-- The registers of a virtio device that is reserved: it works, and the operating system leaves it
  alone. -/
  | kept
  deriving DecidableEq, Repr

/-- One thing the tree describes. -/
structure Finding where
  /-- What it is. -/
  kind : Kind
  /-- The name of its node, or an empty range at 0 if it comes from no node. -/
  name : Span := ⟨0, 0⟩
  /-- Its addresses, if it has any. -/
  range : Span := ⟨0, 0⟩
  /-- Its interrupt, by the GIC's own number, or 0. -/
  interrupt : Nat := 0
  /-- For an interrupt, that it is edge-triggered. For PSCI, that it is called with
  `smc` and not `hvc`. -/
  flag : Bool := false
  /-- For a pool, a reserved range or a window, its handle. For a virtio device, reserved or not, the handle
  of the pool or the window it must use. 0 if there is none. -/
  link : Nat := 0
  deriving DecidableEq, Repr

/-- Why a tree is refused. -/
inductive Refusal where
  /-- It is not in the format, or a node the firmware needs makes no sense. -/
  | malformed
  /-- It describes more than the caller has room for. -/
  | full
  deriving DecidableEq, Repr

/-- A list of findings, or a refusal. -/
abbrev Answer := Except Refusal (List Finding)

/-- Whether a range is inside is a matter of one comparison. -/
instance (s : Span) (size : Nat) : Decidable (s.Inside size) :=
  inferInstanceAs (Decidable (s.start + s.length ≤ size))

/-- Adds a finding, if there is room for one more. -/
def add (room : Nat) (found : List Finding) (f : Finding) : Answer :=
  if found.length < room then .ok (found ++ [f]) else .error .full

/-- Adds a finding with addresses. An empty range is passed over. One that runs past
the end of the address space refuses the tree. -/
def place (room : Nat) (found : List Finding) (f : Finding) : Answer :=
  if f.range.length = 0 then .ok found
  else if f.range.Inside (2 ^ 64) then add room found f
  else .error .malformed

/-! ## Text -/

/-- A text as the tree stores it: its bytes and a closing zero. -/
def closed (text : String) : List UInt8 := text.toList.map (·.toUInt8) ++ [0]

/-- These bytes stand at this offset. -/
def standsAt (t : Bytes) (at_ : Nat) : List UInt8 → Bool
  | [] => true
  | c :: cs => t.byte at_ == c && standsAt t (at_ + 1) cs

/-- The text stands at the start of a range, with its closing zero. -/
def begins (t : Bytes) (s : Span) (text : String) : Bool :=
  (closed text).length ≤ s.length && standsAt t s.start (closed text)

/-- The range holds the text and its closing zero, and nothing else. -/
def is (t : Bytes) (s : Span) (text : String) : Bool :=
  (closed text).length = s.length && standsAt t s.start (closed text)

/-! ## The header -/

/-- Where the parts of a tree are. -/
structure Header where
  /-- The first entry of the reservation block. -/
  reservations : Nat
  /-- The size the tree states for itself. -/
  total : Nat
  /-- The structure block. -/
  structure_ : Span
  /-- The strings block. -/
  strings : Span
  deriving DecidableEq, Repr

/-- The size a tree states, if its first eight bytes are those of a tree that is
neither shorter than its header nor longer than the 2 MiB that Linux allows. -/
def size? (t : Bytes) : Option Nat :=
  if t.big 0 4 = 0xd00dfeed ∧ 40 ≤ t.big 4 4 ∧ t.big 4 4 ≤ 2 ^ 21 then some (t.big 4 4) else none

/-- Reads the header. Every part must lie inside the size the tree states, and that
inside the bytes there are. A version above 17 is accepted if it says that a reader of
version 17 understands it. -/
def header? (t : Bytes) : Option Header :=
  if t.size < 40 then none else
  match size? t with
  | none => none
  | some total =>
    let h : Header := ⟨t.big 16 4, total, ⟨t.big 8 4, t.big 36 4⟩, ⟨t.big 12 4, t.big 32 4⟩⟩
    if total ≤ t.size ∧ 17 ≤ t.big 20 4 ∧ t.big 24 4 ≤ 17 ∧
        h.reservations % 8 = 0 ∧ h.structure_.start % 4 = 0 ∧
        40 ≤ h.structure_.start ∧ h.structure_.Inside total ∧ h.strings.Inside total
    then some h else none

/-! ## The reservation block -/

/-- The entries from `p` on: an address and a size of 64 bits each. An entry of two
zeros is the end. `fuel` is more than there can be. -/
def reservations (t : Bytes) (total room : Nat) : (fuel p : Nat) → List Finding → Answer
  | 0, _, _ => .error .malformed
  | fuel + 1, p, found =>
    if total < p + 16 then .error .malformed
    else if t.big p 8 = 0 ∧ t.big (p + 8) 8 = 0 then .ok found
    else match place room found { kind := .reserved, range := ⟨t.big p 8, t.big (p + 8) 8⟩ } with
      | .ok found => reservations t total room fuel (p + 16) found
      | .error e => .error e

/-! ## The structure block -/

/-- One piece of the structure block. -/
inductive Token where
  /-- A node begins. Its name does not include the closing zero. -/
  | opens (name : Span)
  /-- The innermost open node ends. -/
  | closes
  /-- A property of the innermost open node. Its name is an offset in the strings. -/
  | property (name : Nat) (value : Span)
  /-- Nothing. -/
  | nothing
  deriving DecidableEq, Repr

/-- The next multiple of 4. -/
def align (p : Nat) : Nat := (p + 3) / 4 * 4

/-- The first zero byte at or after `p` and before `stop`. -/
def firstZero (t : Bytes) (p stop : Nat) : Option Nat :=
  ((List.range (stop - p)).find? fun i => t.byte (p + i) == 0).map (p + ·)

/-- The piece at `p` and where the next one starts. The block ends at `stop`. -/
def token? (t : Bytes) (stop p : Nat) : Option (Token × Nat) :=
  if stop < p + 4 then none
  else if t.big p 4 = 1 then
    (firstZero t (p + 4) stop).map fun z => (.opens ⟨p + 4, z - (p + 4)⟩, align (z + 1))
  else if t.big p 4 = 2 then some (.closes, p + 4)
  else if t.big p 4 = 3 then
    if stop < p + 12 then none
    else if stop < p + 12 + t.big (p + 4) 4 then none
    else some (.property (t.big (p + 8) 4) ⟨p + 12, t.big (p + 4) 4⟩,
      align (p + 12 + t.big (p + 4) 4))
  else if t.big p 4 = 4 then some (.nothing, p + 4)
  else none

/-! ## Nodes -/

/-- An open node, as far as it has been read. -/
structure Node where
  /-- Its name. -/
  name : Span
  /-- Its properties in order: where each name is in the strings, and each value. -/
  properties : List (Nat × Span) := []
  deriving DecidableEq, Repr

/-- The property at this place in the strings has this name. -/
def named (t : Bytes) (h : Header) (name : Nat) (text : String) : Bool :=
  name ≤ h.strings.length &&
    begins t ⟨h.strings.start + name, h.strings.length - name⟩ text

/-- The value of a node's property. If there are several of one name, the first counts,
as it does for Linux. -/
def Node.value? (t : Bytes) (h : Header) (n : Node) (text : String) : Option Span :=
  (n.properties.find? fun p => named t h p.1 text).map (·.2)

/-- A property that is one 32-bit number: `absent` if it is not there, `none` if it
has another length. -/
def Node.number? (t : Bytes) (h : Header) (n : Node) (text : String) (absent : Nat) :
    Option Nat :=
  match n.value? t h text with
  | none => some absent
  | some v => if v.length = 4 then some (t.big v.start 4) else none

/-- How many 32-bit cells make an address and a size in the `reg` of a node's
children. Only 1 and 2 are supported. -/
def Node.cells? (t : Bytes) (h : Header) (n : Node) : Option (Nat × Nat) :=
  match n.number? t h "#address-cells" 2, n.number? t h "#size-cells" 1 with
  | some a, some s => if (a = 1 ∨ a = 2) ∧ (s = 1 ∨ s = 2) then some (a, s) else none
  | _, _ => none

/-- A node is in use unless its `status` says otherwise. -/
def Node.inUse (t : Bytes) (h : Header) (n : Node) : Bool :=
  match n.value? t h "status" with
  | none => true
  | some v => is t v "okay" || is t v "ok"

/-- A node is reserved if its `status` says so: it works, and belongs to other software than the
operating system. -/
def Node.isKept (t : Bytes) (h : Header) (n : Node) : Bool :=
  (n.value? t h "status").any (is t · "reserved")

/-- The ranges in a value, each an address of `a` cells and a size of `s`. If `lead` is not 0,
that many cells before each address say where a device sees the range. The firmware gives
devices the addresses that it uses itself, so a range that they see elsewhere counts as
empty. -/
def rangesOf? (t : Bytes) (v : Span) (lead a s : Nat) : Option (List Span) :=
  let each := 4 * (lead + a + s)
  if v.length % each = 0 then
    some <| (List.range (v.length / each)).map fun i =>
      let p := v.start + i * each
      let first := t.big (p + 4 * lead) (4 * a)
      ⟨first, if lead = 0 ∨ t.big p (4 * lead) = first then
        t.big (p + 4 * lead + 4 * a) (4 * s) else 0⟩
  else none

/-- The ranges in a node's `reg`, given its parent's cells. None, if it has no `reg`. -/
def Node.ranges? (t : Bytes) (h : Header) (n : Node) (cells : Option (Nat × Nat)) :
    Option (List Span) :=
  match n.value? t h "reg", cells with
  | none, _ => some []
  | some _, none => none
  | some v, some (a, s) => rangesOf? t v 0 a s

/-- Entry `i` of a node's `interrupts`, in the GIC's three cells: shared or private, a
number, and flags. Gives the GIC's number and whether it is edge-triggered. -/
def Node.interrupt? (t : Bytes) (h : Header) (n : Node) (i : Nat) : Option (Nat × Bool) :=
  match n.value? t h "interrupts" with
  | none => none
  | some v =>
    if v.length < 12 * i + 12 then none
    else
      let number := t.big (v.start + 12 * i + 4) 4
      let edge := t.big (v.start + 12 * i + 8) 4 % 4 ≠ 0
      if t.big (v.start + 12 * i) 4 = 0 ∧ number < 988 then some (number + 32, edge)
      else if t.big (v.start + 12 * i) 4 = 1 ∧ number < 16 then some (number + 16, edge)
      else none

/-- The first text in a list of texts that `known` maps to something. A text starts at
the start of the list or after a zero. -/
def firstKnown (t : Bytes) (v : Span) (known : List (String × Kind)) : Option Kind :=
  (List.range v.length).findSome? fun i =>
    if i = 0 ∨ t.byte (v.start + i - 1) = 0 then
      known.findSome? fun (text, kind) =>
        if begins t ⟨v.start + i, v.length - i⟩ text then some kind else none
    else none

/-- The devices the firmware uses, by `compatible`. -/
def devices : List (String × Kind) :=
  [("virtio,mmio", .virtio), ("arm,pl011", .uart), ("arm,pl031", .clock),
   ("arm,psci-1.0", .psci), ("arm,armv8-timer", .timer),
   ("arm,cortex-a15-gic", .distributor), ("arm,gic-400", .distributor)]

/-- What a child of the root is, if the firmware uses it. -/
def Node.device? (t : Bytes) (h : Header) (n : Node) : Option Kind :=
  if (n.value? t h "device_type").any (is t · "memory") then some .memory
  else (n.value? t h "compatible").bind (firstKnown t · devices)

/-- What a child of `/reserved-memory` is. -/
def Node.reservation (t : Bytes) (h : Header) (n : Node) : Kind :=
  if (n.value? t h "no-map").isSome then .unmapped
  else if ((n.value? t h "compatible").bind
    (firstKnown t · [("restricted-dma-pool", .pool)])).isSome then .pool
  else .reserved

/-- The handle of the pool or the window that a virtio device must use, or 0 if it has
neither. A pool goes first: it is what `memory-region` names. A window is the node that the
device names as its parent for DMA, by the first entry of `interconnects`, if that is called
`dma-mem`. Any other use of `interconnect-names` is not understood. -/
def Node.shared? (t : Bytes) (h : Header) (n : Node) : Option Nat :=
  match n.value? t h "memory-region" with
  | some _ => n.number? t h "memory-region" 0
  | none =>
    match n.value? t h "interconnect-names" with
    | none => some 0
    | some names =>
      match n.value? t h "interconnects" with
      | none => none
      | some v =>
        if begins t names "dma-mem" ∧ 4 ≤ v.length ∧ t.big v.start 4 ≠ 0 then
          some (t.big v.start 4)
        else none

/-! ## From nodes to findings -/

/-- What the next range of the same `reg` is, if it is of use. -/
def Kind.next? : Kind → Option Kind
  | .memory => some .memory
  | .reserved => some .reserved
  | .unmapped => some .unmapped
  | .pool => some .pool
  | .distributor => some .cpuInterface
  | .window => some .window
  | _ => none

/-- Adds a finding for each range of use. -/
def placeAll (room : Nat) (f : Finding) : List Span → List Finding → Answer
  | [], found => .ok found
  | range :: ranges, found =>
    match place room found { f with range := range } with
    | .error e => .error e
    | .ok found =>
      match f.kind.next? with
      | none => .ok found
      | some kind => placeAll room { f with kind := kind } ranges found

/-- The same for a node's `reg`. -/
def Node.placed (t : Bytes) (h : Header) (n : Node) (cells : Option (Nat × Nat)) (room : Nat)
    (f : Finding) (found : List Finding) : Answer :=
  match n.ranges? t h cells with
  | none => .error .malformed
  | some ranges => placeAll room f ranges found

/-- Adds a window for each range of a node's `dma-ranges`, if the node has a handle, so that
devices can name it. `root` are the cells of the root, for addresses as the processor sees
them. Buses with other cells are passed over: no device that the firmware uses is there. -/
def Node.windows (t : Bytes) (h : Header) (n : Node) (root : Option (Nat × Nat)) (room : Nat)
    (found : List Finding) : Answer :=
  match n.value? t h "dma-ranges", n.number? t h "phandle" 0, n.cells? t h, root with
  | some v, some handle, some (lead, s), some (a, _) =>
    if handle = 0 then .ok found
    else match rangesOf? t v lead a s with
      | none => .error .malformed
      | some ranges => placeAll room { kind := .window, name := n.name, link := handle } ranges found
  | _, _, _, _ => .ok found

/-- Adds the registers of a reserved child of the root, if that is a virtio device. The firmware
never uses its interrupt, so it needs none. Any other reserved node is passed over. -/
def Node.describeKept (t : Bytes) (h : Header) (n : Node) (cells : Option (Nat × Nat)) (room : Nat)
    (found : List Finding) : Answer :=
  match n.device? t h with
  | some .virtio =>
    match n.shared? t h with
    | none => .error .malformed
    | some link => n.placed t h cells room { kind := .kept, name := n.name, link := link } found
  | _ => .ok found

/-- Adds what a child of the root describes. -/
def Node.describe (t : Bytes) (h : Header) (n : Node) (cells : Option (Nat × Nat)) (room : Nat)
    (found : List Finding) : Answer :=
  if n.inUse t h then
    match n.device? t h with
    | none => n.windows t h cells room found
    | some .timer =>
      -- The entries are the secure, the physical, the virtual and the hypervisor timer's.
      match n.interrupt? t h 2 with
      | some (i, edge) => add room found { kind := .timer, name := n.name, interrupt := i, flag := edge }
      | none => .error .malformed
    | some .psci =>
      match n.value? t h "method" with
      | none => .error .malformed
      | some v =>
        if is t v "hvc" then add room found { kind := .psci, name := n.name }
        else if is t v "smc" then add room found { kind := .psci, name := n.name, flag := true }
        else .error .malformed
    | some .virtio =>
      match n.interrupt? t h 0, n.shared? t h with
      | some (i, edge), some link =>
        n.placed t h cells room
          { kind := .virtio, name := n.name, interrupt := i, flag := edge, link := link } found
      | _, _ => .error .malformed
    | some kind => n.placed t h cells room { kind := kind, name := n.name } found
  else if n.isKept t h then n.describeKept t h cells room found
  else .ok found

/-- Adds what a child of `/reserved-memory` describes. -/
def Node.reserve (t : Bytes) (h : Header) (n : Node) (cells : Option (Nat × Nat)) (room : Nat)
    (found : List Finding) : Answer :=
  if n.inUse t h then
    match n.number? t h "phandle" 0 with
    | none => .error .malformed
    | some handle =>
      n.placed t h cells room { kind := n.reservation t h, name := n.name, link := handle } found
  else .ok found

/-- Adds what the innermost open node describes, once its properties are over. `open_`
is that node and those around it, from the inside out. -/
def describe (t : Bytes) (h : Header) (room : Nat) (open_ : List Node) (found : List Finding) :
    Answer :=
  match open_ with
  | [n, root] => n.describe t h (root.cells? t h) room found
  | [n, parent, _] =>
    if is t ⟨parent.name.start, parent.name.length + 1⟩ "reserved-memory" then
      n.reserve t h (parent.cells? t h) room found
    else .ok found
  | _ => .ok found

/-- Reads the structure block from `p` on. `reading` says that the properties of the
innermost open node are not over: in the format, they all come before its children.
`fuel` is more than there are pieces. -/
def walk (t : Bytes) (h : Header) (room : Nat) :
    (fuel p : Nat) → (open_ : List Node) → (reading : Bool) → List Finding → Answer
  | 0, _, _, _, _ => .error .malformed
  | fuel + 1, p, open_, reading, found =>
    match token? t (h.structure_.start + h.structure_.length) p with
    | none => .error .malformed
    | some (.nothing, p) => walk t h room fuel p open_ reading found
    | some (.property name value, p) =>
      match reading, open_ with
      | true, n :: rest =>
        walk t h room fuel p ({ n with properties := n.properties ++ [(name, value)] } :: rest)
          true found
      | _, _ => .error .malformed
    | some (.opens name, p) =>
      match if reading then describe t h room open_ found else .ok found with
      | .error e => .error e
      | .ok found => walk t h room fuel p ({ name := name } :: open_) true found
    | some (.closes, p) =>
      match open_ with
      | [] => .error .malformed
      | _ :: rest =>
        match if reading then describe t h room open_ found else .ok found with
        | .error e => .error e
        | .ok found => if rest = [] then .ok found else walk t h room fuel p rest false found

/-- Everything a tree tells the firmware: first the ranges of its reservation block,
then what its nodes describe, in the tree's order. At most `room` findings. -/
def read (t : Bytes) (room : Nat) : Answer :=
  match header? t with
  | none => .error .malformed
  | some h =>
    match reservations t h.total room t.size h.reservations [] with
    | .error e => .error e
    | .ok found => walk t h room t.size h.structure_.start [] false found

end LeanBoot.Spec.DeviceTree

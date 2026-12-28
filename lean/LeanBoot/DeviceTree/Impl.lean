-- SPDX-License-Identifier: MIT
import LeanBoot.Text.Impl

/-!
# Device tree reader: the code that runs

One pass over the tree. The answer and everything the pass has to remember are in the
caller's words:

| Word | Holds |
|---|---|
| 0 | the status: 0 done, 1 malformed, 2 full |
| 1 | how many findings there are |
| 2 | how many nodes are open |
| 3 | 1 while the innermost one's properties are not over |
| 4, 5 | its name: start and length |
| 6 | the cells of the root's children: `4 * address + size`, or 0 if unusable |
| 7, 8 | the same for the child of the root that is open, and whether it is `/reserved-memory` |
| 9 to 12 | the finding being made: kind, interrupt, flag, link |
| 13 | what the last inner loop found |
| 16 to 29 | the innermost node's known properties, `2 ^ 32 * start + length`, or 0 |
| 32 on | the findings, 8 words each |

The status is 1 whenever work is under way, and becomes 0 only when a step is done. So a
loop that ran out of rounds would refuse the tree.

`LeanBoot.DeviceTree.Refinement` proves that this answers what
`LeanBoot.DeviceTree.Spec` says.
-/

namespace LeanBoot.Core.DeviceTree

variable {n w : UInt64}

open Mem (word put)

/-! ## Findings -/

/-- How many findings fit. -/
@[inline] def room (w : UInt64) : UInt64 := (w - 32) / 8

/-- Adds the finding in words 9 to 12, with this range. -/
def append (m : Mem w) (start length : UInt64) : Mem w :=
  let count := word m 1
  if h : count < room w then
    have inside (k : UInt64) (hk : k.toNat < 8) : (32 + count * 8 + k).toNat < w.toNat := by
      have := m.room
      simp only [room, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, UInt64.toNat_sub,
        UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod] at h ⊢
      have := w.toNat_lt
      omega
    let at_ := 32 + count * 8
    let m := m.set (at_ + 0) (word m 9) (inside 0 (by decide))
    let m := m.set (at_ + 1) (word m 4) (inside 1 (by decide))
    let m := m.set (at_ + 2) (word m 5) (inside 2 (by decide))
    let m := m.set (at_ + 3) start (inside 3 (by decide))
    let m := m.set (at_ + 4) length (inside 4 (by decide))
    let m := m.set (at_ + 5) (word m 10) (inside 5 (by decide))
    let m := m.set (at_ + 6) (word m 11) (inside 6 (by decide))
    let m := m.set (at_ + 7) (word m 12) (inside 7 (by decide))
    put (put m 1 (count + 1)) 0 0
  else put m 0 2

/-- The same, but passes over an empty range and refuses one that wraps. -/
@[inline] def place (m : Mem w) (start length : UInt64) : Mem w :=
  if length = 0 then put m 0 0
  else if start ≤ 0 - length then append m start length
  else m

/-- A big-endian number of 64 bits. -/
@[inline] def double (t : @& Input n) (p : UInt64) : UInt64 :=
  t.cell p * 4294967296 + t.cell (p + 4)

/-- The entries of the reservation block from `p` on. -/
def reservations (t : @& Input n) (total p : UInt64) (m : Mem w) : Mem w :=
  loop n p m fun p m =>
    if total < p + 16 then .stop m
    else
      let start := double t p
      let length := double t (p + 8)
      if start = 0 ∧ length = 0 then .stop (put m 0 0)
      else
        let m := place m start length
        if word m 0 = 0 then .again (p + 16) (put m 0 1) else .stop m

/-! ## Properties of the innermost node -/

/-- The number of a property the reader knows, or 14. -/
def known (t : @& Input n) (p length : UInt64) : UInt64 :=
  if begins% t p length "#address-cells" then 0
  else if begins% t p length "#size-cells" then 1
  else if begins% t p length "compatible" then 2
  else if begins% t p length "status" then 3
  else if begins% t p length "reg" then 4
  else if begins% t p length "device_type" then 5
  else if begins% t p length "interrupts" then 6
  else if begins% t p length "method" then 7
  else if begins% t p length "memory-region" then 8
  else if begins% t p length "phandle" then 9
  else if begins% t p length "no-map" then 10
  else if begins% t p length "dma-ranges" then 11
  else if begins% t p length "interconnects" then 12
  else if begins% t p length "interconnect-names" then 13
  else 14

/-- Where property `k` is. -/
@[inline] def value (m : @& Mem w) (k : UInt64) (h : (16 + k).toNat < 32 := by decide) :
    UInt64 := word m (16 + k) h

/-- The start of a value. -/
@[inline] def start (v : UInt64) : UInt64 := v / 4294967296

/-- The length of a value. -/
@[inline] def length (v : UInt64) : UInt64 := v % 4294967296

/-- A property that is one 32-bit number: `absent` if it is not there, and `2 ^ 32` if it
has another length. -/
@[inline] def number (t : @& Input n) (v absent : UInt64) : UInt64 :=
  if v = 0 then absent else if length v = 4 then t.cell (start v) else 4294967296

/-- The innermost node's cells for its children. -/
def cells (t : @& Input n) (m : @& Mem w) : UInt64 :=
  let a := number t (value m 0) 2
  let s := number t (value m 1) 1
  if (a = 1 ∨ a = 2) ∧ (s = 1 ∨ s = 2) then a * 4 + s else 0

/-- Whether the innermost node is in use. -/
def inUse (t : @& Input n) (m : @& Mem w) : Bool :=
  let v := value m 3
  let p := start v
  v == 0 || is% t p (length v) "okay" || is% t p (length v) "ok"

/-- Whether the innermost node is reserved. -/
def isKept (t : @& Input n) (m : @& Mem w) : Bool :=
  let v := value m 3
  let p := start v
  v != 0 && is% t p (length v) "reserved"

/-- Entry `i` of the innermost node's `interrupts`: twice its number, and 1 more if it is
edge-triggered. 0 if it makes no sense. -/
def interrupt (t : @& Input n) (m : @& Mem w) (i : UInt64) : UInt64 :=
  let v := value m 6
  if v = 0 ∨ length v < 12 * i + 12 then 0
  else
    let p := start v + 12 * i
    let kind := t.cell p
    let number := t.cell (p + 4)
    let edge := if t.cell (p + 8) % 4 = 0 then 0 else 1
    if kind = 0 ∧ number < 988 then (number + 32) * 2 + edge
    else if kind = 1 ∧ number < 16 then (number + 16) * 2 + edge
    else 0

/-- The kind of a device by one text of its `compatible`, or 0. -/
def device (t : @& Input n) (p length : UInt64) : UInt64 :=
  if begins% t p length "virtio,mmio" then 9
  else if begins% t p length "arm,pl011" then 10
  else if begins% t p length "arm,pl031" then 11
  else if begins% t p length "arm,psci-1.0" then 8
  else if begins% t p length "arm,armv8-timer" then 7
  else if begins% t p length "arm,cortex-a15-gic" then 5
  else if begins% t p length "arm,gic-400" then 5
  else 0

/-- The same for a child of `/reserved-memory`. -/
def poolKind (t : @& Input n) (p length : UInt64) : UInt64 :=
  if begins% t p length "restricted-dma-pool" then 4 else 0

/-- Leaves in word 13 what `kind` says of the first text of `compatible` that it knows. -/
@[inline] def firstKnown (t : @& Input n) (m : Mem w) (kind : UInt64 → UInt64 → UInt64) :
    Mem w :=
  let v := value m 2
  let p := start v
  let len := length v
  loop len 0 (put m 13 0) fun i m =>
    if i = 0 ∨ t.at (p + i - 1) = 0 then
      let k := kind (p + i) (len - i)
      if k = 0 then .again (i + 1) m else .stop (put m 13 k)
    else .again (i + 1) m

/-! ## From nodes to findings -/

/-- What the next range of the same `reg` is, or 0 if it is of no use. -/
@[inline] def next (kind : UInt64) : UInt64 :=
  if kind ≤ 4 then kind else if kind = 5 then 6 else if kind = 12 then 12 else 0

/-- Adds a finding like the one in words 9 to 12 for each range of use in the value `v`. Each
is an address and a size, after `lead` cells with the address that devices see. -/
def ranged (t : @& Input n) (m : Mem w) (v lead cells : UInt64) : Mem w :=
  let a := cells / 4
  let size := (lead + a + cells % 4) * 4
  let count := length v / size
  if count * size = length v then
    loop (count + 1) (start v) m fun p m =>
      if p = start v + length v then .stop (put m 0 0)
      else
        let q := p + lead * 4
        let first := if a = 1 then t.cell q else double t q
        let r := q + a * 4
        let len := if cells % 4 = 1 then t.cell r else double t r
        let len := if lead = 0 then len
          else if (if lead = 1 then t.cell p else double t p) = first then len else 0
        let m := place m first len
        if word m 0 = 0 then
          let k := next (word m 9)
          if k = 0 then .stop m else .again (p + size) (put (put m 9 k) 0 1)
        else .stop m
  else m

/-- The same for the innermost node's `reg`. -/
def placed (t : @& Input n) (m : Mem w) (cells : UInt64) : Mem w :=
  let v := value m 4
  if v = 0 then put m 0 0
  else if cells = 0 then m
  else ranged t m v 0 cells

/-- Starts a finding. -/
@[inline] def finding (m : Mem w) (kind interrupt flag link : UInt64) : Mem w :=
  put (put (put (put m 9 kind) 10 interrupt) 11 flag) 12 link

/-- The handle of the pool or the window that a virtio device must use, 0 if it has neither, or
`2 ^ 32` if that makes no sense. -/
def shared (t : @& Input n) (m : @& Mem w) : UInt64 :=
  let v := value m 8
  if v = 0 then
    let names := value m 13
    if names = 0 then 0
    else
      let v := value m 12
      let p := start names
      if begins% t p (length names) "dma-mem" then
        if length v < 4 then 4294967296
        else
          let handle := t.cell (start v)
          if handle = 0 then 4294967296 else handle
      else 4294967296
  else number t v 0

/-- Adds the windows of a child of the root: the ranges of its `dma-ranges`. -/
def windows (t : @& Input n) (m : Mem w) : Mem w :=
  let v := value m 11
  let handle := number t (value m 9) 0
  let own := word m 7
  let root := word m 6
  if v = 0 ∨ handle = 0 ∨ handle = 4294967296 ∨ own = 0 ∨ root = 0 then put m 0 0
  else ranged t (finding m 12 0 0 handle) v (own / 4) (root / 4 * 4 + own % 4)

/-- Adds the registers of a reserved child of the root, if that is a virtio device. -/
def describeKept (t : @& Input n) (m : Mem w) : Mem w :=
  let v := value m 5
  let p := start v
  if v != 0 && is% t p (length v) "memory" then put m 0 0
  else
    let m := firstKnown t m (device t)
    if word m 13 = 9 then
      let c := word m 6
      let link := shared t m
      if link = 4294967296 then m else placed t (finding m 13 0 0 link) c
    else put m 0 0

/-- Adds what a child of the root describes. -/
def describe (t : @& Input n) (m : Mem w) : Mem w :=
  if inUse t m then
    let v := value m 5
    let p := start v
    if v != 0 && is% t p (length v) "memory" then
      let c := word m 6
      placed t (finding m 1 0 0 0) c
    else
      let m := firstKnown t m (device t)
      let kind := word m 13
      if kind = 0 then windows t m
      else if kind = 7 then
        let i := interrupt t m 2
        if i = 0 then m else append (finding m 7 (i / 2) (i % 2) 0) 0 0
      else if kind = 8 then
        let v := value m 7
        let p := start v
        if is% t p (length v) "hvc" then append (finding m 8 0 0 0) 0 0
        else if is% t p (length v) "smc" then append (finding m 8 0 1 0) 0 0
        else m
      else
        let c := word m 6
        if kind = 9 then
          let i := interrupt t m 0
          let link := shared t m
          if i = 0 ∨ link = 4294967296 then m
          else placed t (finding m 9 (i / 2) (i % 2) link) c
        else placed t (finding m kind 0 0 0) c
  else if isKept t m then describeKept t m
  else put m 0 0

/-- Adds what a child of `/reserved-memory` describes. -/
def reserve (t : @& Input n) (m : Mem w) : Mem w :=
  if inUse t m then
    let handle := number t (value m 9) 0
    if handle = 4294967296 then m
    else
      let c := word m 7
      if value m 10 = 0 then
        let m := firstKnown t m (poolKind t)
        let kind := if word m 13 = 0 then 2 else 4
        placed t (finding m kind 0 0 handle) c
      else placed t (finding m 3 0 0 handle) c
  else put m 0 0

/-- Ends the properties of the innermost node, if they are not over: adds what it
describes, and keeps what its children need of it. -/
def settle (t : @& Input n) (m : Mem w) : Mem w :=
  if word m 3 = 0 then put m 0 0
  else
    let depth := word m 2
    if depth = 1 then
      let c := cells t m
      put (put m 6 c) 0 0
    else if depth = 2 then
      let c := cells t m
      let name := word m 4
      let r := if is% t name (word m 5 + 1) "reserved-memory" then 1 else 0
      describe t (put (put m 7 c) 8 r)
    else if depth = 3 ∧ word m 8 = 1 then reserve t m
    else put m 0 0

/-! ## The structure block -/

/-- Leaves in word 13 the place of the first zero byte from `p` on, or `stop`. -/
def firstZero (t : @& Input n) (p stop : UInt64) (m : Mem w) : Mem w :=
  loop (stop - p) p (put m 13 stop) fun p m =>
    if t.at p = 0 then .stop (put m 13 p) else .again (p + 1) m

/-- The next multiple of 4. -/
@[inline] def align (p : UInt64) : UInt64 := (p + 3) / 4 * 4

/-- Opens a node. Its properties matter only if it is near the root. -/
def push (m : Mem w) (name length : UInt64) : Mem w :=
  let depth := word m 2
  let m := put (put (put (put (put m 0 1) 2 (depth + 1)) 3 1) 4 name) 5 length
  if depth < 3 then
    let m := put (put (put (put m 16 0) 17 0) 18 0) 19 0
    let m := put (put (put (put m 20 0) 21 0) 22 0) 23 0
    put (put (put (put (put (put m 24 0) 25 0) 26 0) 27 0) 28 0) 29 0
  else m

/-- Keeps the place of known property `k`, if it is the first of its name. -/
@[inline] def keep (m : Mem w) (k place : UInt64) : Mem w :=
  if h : k < 14 then
    have : (16 + k).toNat < 32 := by
      simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_ofNat] at h ⊢
      omega
    if value m k this = 0 then put m (16 + k) place this else m
  else m

/-- Notes a property of the innermost node, if that is near the root. -/
def note (t : @& Input n) (strings size name start length : UInt64) (m : Mem w) : Mem w :=
  if word m 2 ≤ 3 ∧ name ≤ size then
    keep m (known t (strings + name) (size - name)) (start * 4294967296 + length)
  else m

/-- The structure block from `p` to `stop`. -/
def walk (t : @& Input n) (strings size stop p : UInt64) (m : Mem w) : Mem w :=
  loop n p m fun p m =>
    if stop < p + 4 then .stop m
    else
      let token := t.cell p
      if token = 3 then
        if word m 3 = 0 ∨ stop < p + 12 then .stop m
        else
          let len := t.cell (p + 4)
          if stop < p + 12 + len then .stop m
          else .again (align (p + 12 + len)) (note t strings size (t.cell (p + 8)) (p + 12) len m)
      else if token = 1 then
        let m := firstZero t (p + 4) stop m
        let z := word m 13
        if z = stop then .stop m
        else
          let m := settle t m
          if word m 0 = 0 then .again (align (z + 1)) (push m (p + 4) (z - (p + 4)))
          else .stop m
      else if token = 2 then
        if word m 2 = 0 then .stop m
        else
          let m := settle t m
          if word m 0 = 0 then
            let depth := word m 2
            if depth = 1 then .stop m
            else .again (p + 4) (put (put (put m 0 1) 2 (depth - 1)) 3 0)
          else .stop m
      else if token = 4 then .again (p + 4) m
      else .stop m

/-! ## The calls -/

/-- The size of the tree whose first eight bytes are this big-endian number, or 0 if they
are not a tree's or the size is not one the firmware accepts. -/
@[export lean_boot_tree_size]
def size (first : UInt64) : UInt64 :=
  let size := first % 4294967296
  if first / 4294967296 = 0xd00dfeed ∧ 40 ≤ size ∧ size ≤ 2097152 then size else 0

/-- Reads a tree of `n` bytes into `w` words. -/
def readTree (t : @& Input n) (m : Mem w) : Mem w :=
  let m := put (put m 0 1) 1 0
  let total := size (double t 0)
  let reserved := t.cell 16
  let at_ := t.cell 8
  let length := t.cell 36
  let strings := t.cell 12
  let stringsLength := t.cell 32
  if 40 ≤ n ∧ total ≠ 0 ∧ total ≤ n ∧ 17 ≤ t.cell 20 ∧ t.cell 24 ≤ 17 ∧ reserved % 8 = 0 ∧
      at_ % 4 = 0 ∧ 40 ≤ at_ ∧ at_ + length ≤ total ∧ strings + stringsLength ≤ total then
    let m := reservations t total reserved (finding (put (put m 4 0) 5 0) 2 0 0 0)
    if word m 0 = 0 then
      walk t strings stringsLength (at_ + length) at_ (put (put (put m 0 1) 2 0) 3 0)
    else m
  else m

/-- The same, as the caller calls it. What the words held does not matter. -/
@[export lean_boot_tree_read]
def read (n w : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (readTree t m)

end LeanBoot.Core.DeviceTree

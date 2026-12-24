-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Memory

/-!
# Memory map: the code that runs

The map and what a call has to remember are in the caller's words:

| Word | Holds |
|---|---|
| 0 | the status: 0 done, 1 invalid parameter, 2 out of resources, 3 not found, 4 ended |
| 1 | the address that was handed out, or 0 |
| 2 | how many runs there are |
| 3 | the map key |
| 4 | 1 once boot services have ended |
| 5 | what the last search found: the place of a run, plus 1, or 0 |
| 6 | the run that the next ones may be joined to |
| 8 to 11 | an entry of the map: kind, address, pages, attributes |
| 32 on | the runs in order, 4 words each |

The words of a run are its first page, how many pages, `2 ^ 32 * owner + kind`, and what was
asked for. Kinds have UEFI's numbers. An owner is 0 for free memory, 1 for the firmware, 2
for `AllocatePages` and 3 for a block of the pool.

`LeanBoot.Refinement.MemoryMap` proves that this answers what `LeanBoot.Spec.MemoryMap`
says.
-/

namespace LeanBoot.Core.MemoryMap

variable {w : UInt64}

open Mem (word put)

/-! ## Runs -/

/-- How many runs fit. -/
@[inline] def slots (w : UInt64) : UInt64 := (w - 32) / 4

theorem word_inside {i k : UInt64} (room : 32 ≤ w.toNat) (h : i < slots w) (hk : k.toNat < 4) :
    (32 + i * 4 + k).toNat < w.toNat := by
  simp only [slots, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, UInt64.toNat_sub,
    UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h ⊢
  have := w.toNat_lt
  omega

/-- Word `k` of run `i`. -/
@[inline] def part (m : @& Mem w) (i k : UInt64) (h : i < slots w)
    (hk : k.toNat < 4 := by decide) : UInt64 :=
  m.get (32 + i * 4 + k) (word_inside m.room h hk)

/-- Changes word `k` of run `i`. -/
@[inline] def setPart (m : Mem w) (i k v : UInt64) (h : i < slots w)
    (hk : k.toNat < 4 := by decide) : Mem w :=
  m.set (32 + i * 4 + k) v (word_inside m.room h hk)

/-- Writes run `i`. -/
@[inline] def write (m : Mem w) (i first count tag asked : UInt64) (h : i < slots w) : Mem w :=
  setPart (setPart (setPart (setPart m i 0 first h) i 1 count h) i 2 tag h) i 3 asked h

/-- Whose a run is. -/
@[inline] def owner (tag : UInt64) : UInt64 := tag / 4294967296

/-- Leaves in word 5 the place of the last run that is `good`, plus 1, or 0. -/
@[inline] def last (m : Mem w) (good : UInt64 → UInt64 → UInt64 → UInt64 → Bool) : Mem w :=
  loop (word m 2) (word m 2) (put m 5 0) fun x m =>
    if h : x - 1 < slots w then
      if good (part m (x - 1) 0 h) (part m (x - 1) 1 h) (part m (x - 1) 2 h)
          (part m (x - 1) 3 h) then .stop (put m 5 x)
      else .again (x - 1) m
    else .stop m

/-- Moves the runs from place `i` on up by `up` places. -/
def gap (i up : UInt64) (m : Mem w) : Mem w :=
  let n := word m 2
  loop (n - i) n m fun x m =>
    if h : x - 1 < slots w ∧ x - 1 + up < slots w then
      .again (x - 1) (write m (x - 1 + up) (part m (x - 1) 0 h.1) (part m (x - 1) 1 h.1)
        (part m (x - 1) 2 h.1) (part m (x - 1) 3 h.1) h.2)
    else .stop m

/-- From run `k` on, joins each run to the one before it where that can be done. Word 6 ends
with the place of the last run. -/
def joinRuns (k : UInt64) (m : Mem w) : Mem w :=
  let n := word m 2
  loop (n - k - 1) (k + 1) (put m 6 k) fun x m =>
    let at_ := word m 6
    if h : x < slots w ∧ at_ < slots w ∧ at_ + 1 < slots w then
      let first := part m x 0 h.1
      let count := part m x 1 h.1
      let tag := part m x 2 h.1
      let asked := part m x 3 h.1
      let count' := part m at_ 1 h.2.1
      if part m at_ 0 h.2.1 + count' = first ∧ part m at_ 2 h.2.1 = tag ∧
          part m at_ 3 h.2.1 = 0 ∧ asked = 0 then
        .again (x + 1) (setPart m at_ 1 (count' + count) h.2.1)
      else .again (x + 1) (put (write m (at_ + 1) first count tag asked h.2.2) 6 (at_ + 1))
    else .stop m

/-- The same, with the new number of runs. -/
@[inline] def join (k : UInt64) (m : Mem w) : Mem w :=
  let m := joinRuns k m
  put m 2 (word m 6 + 1)

/-- Ends a change at place `i`, with this many runs before joining. -/
@[inline] def finish (m : Mem w) (i n address : UInt64) : Mem w :=
  let m := join (if i = 0 then 0 else i - 1) (put m 2 n)
  let key := word m 3
  put (put (put m 3 (key + 1)) 0 0) 1 address

/-- Replaces part of run `i`, which is the pages from `f` to `stop` with tag `t` and `a`
asked for, by a new run, and answers with an address. `l` and `r` are 1 if something is left
of it before and after the new run, and otherwise 0. If there is no room, nothing changes. -/
@[inline] def replaceRun (m : Mem w) (i f stop t a l r first count tag asked address : UInt64)
    (h : i < slots w) : Mem w :=
  let n := word m 2
  if h' : n + l + r ≤ slots w ∧ word m 3 ≠ 18446744073709551615 ∧ i + l < slots w ∧
      i + l + r < slots w then
    let m := if l + r = 0 then m else gap (i + 1) (l + r) m
    let m := if l = 0 then m else setPart m i 1 (first - f) h
    let m := if r = 0 then m
      else write m (i + l + r) (first + count) (stop - (first + count)) t a h'.2.2.2
    finish (write m (i + l) first count tag asked h'.2.2.1) i (n + l + r) address
  else put m 0 2

/-- Replaces part of run `i` by a new run, and answers with an address. -/
def change (m : Mem w) (i first count tag asked address : UInt64) : Mem w :=
  if h : i < slots w then
    let f := part m i 0 h
    let stop := f + part m i 1 h
    replaceRun m i f stop (part m i 2 h) (part m i 3 h) (if first = f then 0 else 1)
      (if first + count = stop then 0 else 1) first count tag asked address h
  else put m 0 2

/-! ## Finding room -/

/-- How many pages a kind is given out in. -/
@[inline] def grain (kind : UInt64) : UInt64 :=
  if kind = 0 ∨ kind = 5 ∨ kind = 6 ∨ kind = 10 then 16 else 1

/-- The smallest multiple of `g` that is not below `n`. -/
@[inline] def up (n g : UInt64) : UInt64 := (n + (g - 1)) / g * g

/-- Whether a program may ask for a kind. -/
@[inline] def askable (kind : UInt64) : Bool :=
  kind ≤ 10 && kind != 7 && kind != 8 || 0x70000000 ≤ kind && kind < 4294967296

/-- The first of `n` pages in the run from `first` to `stop`, or 0. `mode` is UEFI's
`EFI_ALLOCATE_TYPE`: 0 anywhere, 1 with no byte above `address`, 2 at `address`. -/
@[inline] def spot (mode address first stop n g : UInt64) : UInt64 :=
  let page := address / 4096
  if mode = 2 then
    if address % 4096 = 0 ∧ page % g = 0 ∧ first ≤ page ∧ page ≤ stop ∧ n ≤ stop - page
      then page else 0
  else
    let limit := page + (address % 4096 + 1) / 4096
    let top := if mode = 0 ∨ stop ≤ limit then stop else limit
    let at_ := (top - n) / g * g
    if n ≤ top ∧ first ≤ at_ then at_ else 0

/-- Gives out `n` pages, or says why not with `failure`. -/
def give (m : Mem w) (kind owner_ mode address n asked failure : UInt64) : Mem w :=
  let g := grain kind
  let m := last m fun first count tag _ =>
    owner tag == 0 && spot mode address first (first + count) n g != 0
  let x := word m 5
  if h : x - 1 < slots w then
    let first := part m (x - 1) 0 h
    let page := spot mode address first (first + part m (x - 1) 1 h) n g
    change m (x - 1) page n (owner_ * 4294967296 + kind) asked (page * 4096)
  else put m 0 failure

/-! ## The calls -/

/-- `AllocatePages`. -/
def allocatePages (m : Mem w) (kind mode address count : UInt64) : Mem w :=
  let m := put m 1 0
  if word m 4 = 0 then
    if askable kind ∧ count ≠ 0 ∧ mode ≤ 2 then
      let failure := if mode = 2 then 3 else 2
      if count ≤ 4503599627370496 then
        let g := grain kind
        give m kind 2 mode address (up count g) (if g = 1 then 0 else count) failure
      else put m 0 failure
    else put m 0 1
  else put m 0 4

/-- `AllocatePool`. -/
def allocatePool (m : Mem w) (kind bytes : UInt64) : Mem w :=
  let m := put m 1 0
  if word m 4 = 0 then
    if askable kind then
      let size := if bytes = 0 then 1 else bytes
      give m kind 3 0 0 (up ((size - 1) / 4096 + 1) (grain kind)) size 2
    else put m 0 1
  else put m 0 4

/-- `FreePages`. -/
def freePages (m : Mem w) (address count : UInt64) : Mem w :=
  let m := put m 1 0
  if word m 4 = 0 then
    if address % 4096 = 0 ∧ count ≠ 0 then
      let page := address / 4096
      let m := last m fun first count tag _ => owner tag == 2 && first ≤ page && page < first + count
      let x := word m 5
      if h : x - 1 < slots w then
        let first := part m (x - 1) 0 h
        let pages := part m (x - 1) 1 h
        let asked := part m (x - 1) 3 h
        if asked = 0 then
          if count ≤ first + pages - page then change m (x - 1) page count 7 0 0
          else put m 0 3
        else if page = first ∧ count = asked then change m (x - 1) first pages 7 0 0
        else put m 0 1
      else put m 0 3
    else put m 0 1
  else put m 0 4

/-- `FreePool`. -/
def freePool (m : Mem w) (address : UInt64) : Mem w :=
  let m := put m 1 0
  if word m 4 = 0 then
    let m := last m fun first _ tag _ => owner tag == 3 && first * 4096 == address
    let x := word m 5
    if h : x - 1 < slots w then
      change m (x - 1) (part m (x - 1) 0 h) (part m (x - 1) 1 h) 7 0 0
    else put m 0 1
  else put m 0 4

/-- The memory side of `ExitBootServices`. -/
def exit (m : Mem w) (key : UInt64) : Mem w :=
  let m := put m 1 0
  if word m 4 = 0 then
    if key = word m 3 then put (put m 4 1) 0 0 else put m 0 1
  else put m 0 4

/-! ## Starting -/

/-- Before anything is known. What the words held does not matter. -/
def fresh (m : Mem w) : Mem w := put (put (put (put (put m 0 0) 1 0) 2 0) 3 0) 4 0

/-- Puts free pages from `first` up to `stop` after the run whose place word 5 has. -/
@[inline] def insert (m : Mem w) (first stop : UInt64) : Mem w :=
  let i := word m 5
  let n := word m 2
  let low := if h : i - 1 < slots w then part m (i - 1) 0 h + part m (i - 1) 1 h else 0
  let high := if h : i < slots w then if i < n then part m i 0 h else stop else stop
  if 4503599627370496 < stop ∨ first < low ∨ high < stop then put m 0 1
  else if h : i < slots w ∧ n < slots w ∧ word m 3 ≠ 18446744073709551615 then
    finish (write (gap i 1 m) i first (stop - first) 7 0 h.1) i (n + 1) 0
  else put m 0 2

/-- Adds the pages from `first` up to `stop` as RAM. -/
@[inline] def addPages (m : Mem w) (first stop : UInt64) : Mem w :=
  if stop ≤ first then put m 0 0
  else insert (last m fun f _ _ _ => f < first) first stop

/-- Adds the whole pages in a range of RAM. -/
def add (m : Mem w) (start length : UInt64) : Mem w :=
  addPages (put m 1 0) (start / 4096 + (start % 4096 + 4095) / 4096)
    (start / 4096 + length / 4096 + (start % 4096 + length % 4096) / 4096)

/-- Takes every page of RAM that a range touches for the firmware. -/
def take (m : Mem w) (start length kind : UInt64) : Mem w :=
  let m := put m 1 0
  if askable kind ∧ kind ≠ 5 ∧ kind ≠ 6 then
    if length = 0 then put m 0 0
    else
      let first := start / 4096
      let stop := start / 4096 + length / 4096 + (start % 4096 + length % 4096 + 4095) / 4096
      loop (slots w + 1) stop (put m 0 2) fun stop m =>
        let m := last m fun f count tag _ =>
          owner tag == 0 && first < stop && f < stop && first < f + count
        let x := word m 5
        if h : x - 1 < slots w then
          let f := part m (x - 1) 0 h
          let s := f + part m (x - 1) 1 h
          let from_ := if f ≤ first then first else f
          let to := if s ≤ stop then s else stop
          let m := change m (x - 1) from_ (to - from_) (4294967296 + kind) 0 0
          if word m 0 = 0 then .again from_ (put m 0 2) else .stop m
        else .stop (put m 0 0)
  else put m 0 1

/-! ## What `GetMemoryMap` shows -/

/-- Writes entry `i` of the map in words 8 to 11. -/
def entry (m : Mem w) (i : UInt64) : Mem w :=
  if h : i < slots w then
    if i < word m 2 then
      let first := part m i 0 h
      let count := part m i 1 h
      let kind := part m i 2 h % 4294967296
      let attributes := if kind = 5 ∨ kind = 6 then 0x8000000000000008 else 8
      put (put (put (put (put m 0 0) 8 kind) 9 (first * 4096)) 10 count) 11 attributes
    else put m 0 3
  else put m 0 3

/-! ## As the caller calls them -/

@[export lean_boot_memory_start, inherit_doc fresh]
def start (w : UInt64) (m : Mem w) : Mem w := fresh m

@[export lean_boot_memory_add, inherit_doc add]
def addCall (w start length : UInt64) (m : Mem w) : Mem w := add m start length

@[export lean_boot_memory_take, inherit_doc take]
def takeCall (w start length kind : UInt64) (m : Mem w) : Mem w := take m start length kind

@[export lean_boot_memory_allocate_pages, inherit_doc allocatePages]
def allocatePagesCall (w kind mode address count : UInt64) (m : Mem w) : Mem w :=
  allocatePages m kind mode address count

@[export lean_boot_memory_free_pages, inherit_doc freePages]
def freePagesCall (w address count : UInt64) (m : Mem w) : Mem w := freePages m address count

@[export lean_boot_memory_allocate_pool, inherit_doc allocatePool]
def allocatePoolCall (w kind bytes : UInt64) (m : Mem w) : Mem w := allocatePool m kind bytes

@[export lean_boot_memory_free_pool, inherit_doc freePool]
def freePoolCall (w address : UInt64) (m : Mem w) : Mem w := freePool m address

@[export lean_boot_memory_exit, inherit_doc exit]
def exitCall (w key : UInt64) (m : Mem w) : Mem w := exit m key

@[export lean_boot_memory_entry, inherit_doc entry]
def entryCall (w i : UInt64) (m : Mem w) : Mem w := entry m i

end LeanBoot.Core.MemoryMap

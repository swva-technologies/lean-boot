-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Rows

/-!
# Page mapping: the code that runs

The page tables are in the caller's words, with what the core has to remember in front of them:

| Word | Holds |
|---|---|
| 0 | the answer: 0 done, 1 order, 2 range, 3 full, 4 unfit, 5 in RAM, 6 firmware, 7 tree, 8 no |
| 1 | the address of word 0 |
| 2, 3 | how many tables there are, and how many there were before this call |
| 4 | the stage: 0 telling, 1 hiding, 2 ready, 3 closed |
| 5 | how many ranges of RAM were told |
| 6 to 11 | the firmware's parts, by page: code, constants, data, guard, stack, end |
| 12, 13 | how the last page looked at may be used, and the first page after its entry |
| 14 | what the last search found: the place of a table, plus 1, or 0 |
| 32 on | a row for each table: its first page, the pages of each of its entries, and the word and the value that link it to the table above |
| 1024 on | the pages that each range of RAM touches: the first, and the first after them |
| 1536 on | the tables, 512 words each |

**What is left to the caller.** The core fills a new table before anything points to it. The
entry that will point to it may be in use, and then the processor must be made to forget the old
one first. So the core does not store it. After each call the caller puts the value of every row
from the number in word 3 on, before the number in word 2, into its word. In
`LeanBoot.Refinement.Mapping` that is `carry`.

Pages are counted by number. An access is 0 for nothing, 1 for open, 2 for code, 3 for constants,
4 for data and 5 for a device.
-/

namespace LeanBoot.Core.Mapping

variable {w : UInt64}

open Mem (word put)
open Rows

/-! ## Entries -/

/-- The bits that say how memory may be used, and that the entry is valid. Bits 53 and 54 are
counted in units of 2^53. -/
@[inline] def bits (a : UInt64) : UInt64 :=
  if a = 1 then 2 * 9007199254740992 + 0x701
  else if a = 2 then 2 * 9007199254740992 + 0x781
  else if a = 3 then 3 * 9007199254740992 + 0x781
  else if a = 4 then 3 * 9007199254740992 + 0x701
  else 3 * 9007199254740992 + 0x705

/-- The entry that maps `size` pages from `first` on to themselves. -/
@[inline] def leaf (first size a : UInt64) : UInt64 :=
  if a = 0 then 0 else first * 4096 + bits a + (if size = 1 then 2 else 0)

/-- How an entry says that memory may be used. -/
@[inline] def accessOf (e : UInt64) : UInt64 :=
  if e % 2 = 0 then 0
  else if e / 4 % 2 = 1 then 5
  else if e / 128 % 2 = 0 then (if e / 9007199254740992 = 3 then 4 else 1)
  else if e / 9007199254740992 = 3 then 3 else 2

/-- Whether this access is what is asked for: 0 to read, 1 to write, 2 to execute, 3 data,
4 open and 5 a device. -/
@[inline] def suits (a need : UInt64) : Bool :=
  if need = 0 then a != 0 && a != 5
  else if need = 1 then a == 1 || a == 4
  else if need = 2 then a == 1 || a == 2
  else if need = 3 then a == 4
  else if need = 4 then a == 1
  else a == 5

/-! ## Words -/

/-- The number of tables that fit. A row of each must fit too. -/
@[inline] def slots (w : UInt64) : UInt64 :=
  if w < 1536 then 0 else if 248 < (w - 1536) / 512 then 248 else (w - 1536) / 512

theorem cell_inside {t i : UInt64} (h : t < slots w) (hi : i < 512) :
    (1536 + t * 512 + i).toNat < w.toNat := by
  have := w.toNat_lt
  unfold slots at h
  split at h
  · simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h; omega
  · split at h <;>
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_div, UInt64.toNat_sub, UInt64.toNat_add,
      UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at * <;> omega

theorem row_inside {t : UInt64} (h : t < slots w) : t < Rows.slots w := by
  have := w.toNat_lt
  unfold slots at h
  unfold Rows.slots
  split at h
  · simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h; omega
  · split at h <;>
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_div, UInt64.toNat_sub,
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at * <;> omega

/-- Entry `i` of table `t`. -/
@[inline] def cell (m : @& Mem w) (t i : UInt64) (h : t < slots w) (hi : i < 512) : UInt64 :=
  m.get (1536 + t * 512 + i) (cell_inside h hi)

/-- Changes it. -/
@[inline] def setCell (m : Mem w) (t i v : UInt64) (h : t < slots w) (hi : i < 512) : Mem w :=
  m.set (1536 + t * 512 + i) v (cell_inside h hi)

/-- Entry `i` of the first table. -/
@[inline] def rootCell (m : @& Mem w) (i : UInt64) (h : 0 < slots w) (hi : i < 512) : UInt64 :=
  m.get (1536 + i) (by simpa using cell_inside h hi)

theorem remainder (x : UInt64) : x % 512 < 512 := by
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  omega

/-! ## Looking -/

/-- Leaves in words 12 and 13 what an entry of `size` pages says of a page in it. -/
@[inline] def tell (m : Mem w) (e p size : UInt64) : Mem w :=
  put (put m 12 (accessOf e)) 13 (p / size * size + size)

/-- Which table an entry points to. -/
@[inline] def target (m : @& Mem w) (e : UInt64) : UInt64 :=
  (e % 281474976710656 - word m 1) / 4096 - 3

/-- Walks the tables as the processor does. -/
def look (m : Mem w) (p : UInt64) : Mem w :=
  if h1 : 0 < slots w then
    let e := rootCell m (p / 262144 % 512) h1 (remainder _)
    if e % 4 = 3 then
      let t := target m e
      if h2 : t < slots w then
        let e := cell m t (p / 512 % 512) h2 (remainder _)
        if e % 4 = 3 then
          let t := target m e
          if h3 : t < slots w then tell m (cell m t (p % 512) h3 (remainder _)) p 1 else m
        else tell m e p 512
      else m
    else tell m e p 262144
  else m

/-- Leaves in word 14 whether every page from `first` on, before `last`, is what is asked for:
1 if so, and otherwise 0. -/
def every (m : Mem w) (first last need : UInt64) : Mem w :=
  loop (word m 2 * 512 + 1) first (put m 14 0) fun p m =>
    if p < last then
      let m := look m p
      if suits (word m 12) need then .again (word m 13) m else .stop m
    else .stop (put m 14 1)

/-- Leaves in word 14 the place of the table of a region, plus 1, or 0. -/
def seek (m : Mem w) (first size : UInt64) : Mem w :=
  loop (word m 2) 0 (put m 14 0) fun t m =>
    if h : t < slots w then
      if part m t 0 (row_inside h) == first && part m t 1 (row_inside h) == size then
        .stop (put m 14 (t + 1))
      else .again (t + 1) m
    else .stop m

theorem ram_inside {j : UInt64} (hw : 2048 ≤ w) (h : j < 256) :
    (1024 + j * 2 + 1).toNat < w.toNat ∧ (1024 + j * 2).toNat < w.toNat := by
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_mul,
    UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  omega

/-- Leaves in word 14 whether a range of RAM has one of these pages: 1 if so, and otherwise 0. -/
def meets (m : Mem w) (first last : UInt64) : Mem w :=
  loop (word m 5) 0 (put m 14 0) fun j m =>
    if h : 2048 ≤ w ∧ j < 256 then
      if m.get (1024 + j * 2) (ram_inside h.1 h.2).2 < last &&
          first < m.get (1024 + j * 2 + 1) (ram_inside h.1 h.2).1 then .stop (put m 14 1)
      else .again (j + 1) m
    else .stop m

/-! ## Changing -/

/-- Fills table `t` with entries that map `size` pages each, from `first` on, all alike. -/
def lay (m : Mem w) (t first size a : UInt64) : Mem w :=
  loop 512 0 m fun i m =>
    if h : t < slots w ∧ i < 512 then
      .again (i + 1) (setCell m t i (leaf (first + i * size) size a) h.1 h.2)
    else .stop m

/-- Gives the region of 512 parts of `size` pages from `first` on a table, if it has none. The
region around it must have one. -/
def give (m : Mem w) (first size : UInt64) : Mem w :=
  if word m 0 = 0 then
    let m := seek m first size
    if word m 14 = 0 then
      let n := word m 2
      if hn : n < slots w then
        let part := size * 512
        let m := seek m (first / (part * 512) * (part * 512)) part
        let t := word m 14 - 1
        if ht : t < slots w then
          let i := first / part % 512
          let m := lay m n first size (accessOf (cell m t i ht (remainder _)))
          let m := write m n first size (1536 + t * 512 + i) (word m 1 + (n + 3) * 4096 + 3)
            (row_inside hn)
          put m 2 (n + 1)
        else m
      else put m 0 3
    else m
  else m

/-- Gives tables to the regions that an edge divides. -/
def cut (m : Mem w) (edge : UInt64) : Mem w :=
  if edge % 262144 = 0 then m
  else
    let m := give m (edge / 262144 * 262144) 512
    if edge % 512 = 0 then m else give m (edge / 512 * 512) 1

/-- Changes the entries of one table whose pages are all in a range. -/
def fillOne (m : Mem w) (t first last a : UInt64) (h : t < slots w) : Mem w :=
  let start := part m t 0 (row_inside h)
  let size := part m t 1 (row_inside h)
  if start < last && first < start + size * 512 then
    let from_ := if first < start then 0 else (first - start) / size
    loop 512 from_ m fun i m =>
      if hi : i < 512 then
        let page := start + i * size
        if page < last then
          if first ≤ page && page + size ≤ last && (size == 1 || cell m t i h hi % 4 != 3) then
            .again (i + 1) (setCell m t i (leaf page size a) h hi)
          else .again (i + 1) m
        else .stop m
      else .stop m
  else m

/-- Changes how the pages from `first` on, before `last`, may be used. The regions that the
edges divide have tables. -/
def fill (m : Mem w) (first last a : UInt64) : Mem w :=
  loop (word m 2) 0 m fun t m =>
    if h : t < slots w then .again (t + 1) (fillOne m t first last a h) else .stop m

/-- The same, with the tables that it takes, if there is room. -/
def change (m : Mem w) (first last a : UInt64) : Mem w :=
  if first < last then
    let m := cut (cut m first) last
    if word m 0 = 0 then fill m first last a else m
  else m

/-! ## The calls -/

/-- Begins a call: everything before it is carried out. -/
@[inline] def begin (m : Mem w) : Mem w :=
  let n := word m 2
  put (put m 0 0) 3 n

/-- The last address of a range that is not empty. It is before the first if the range wraps. -/
@[inline] def final (start length : UInt64) : UInt64 := start + (length - 1)

/-- An empty table. What the words held does not matter. `base` is their address. -/
@[export lean_boot_mapping_start]
def start (w base code constants data guard stack last : UInt64) (m : Mem w) : Mem w :=
  let good := code < constants && constants ≤ data && data ≤ guard && guard ≤ stack &&
    stack ≤ last && last ≤ 134217728 && base % 4096 == 0 && base ≤ 274877906944
  let m := put (put (put (put m 0 0) 1 base) 2 1) 3 1
  let m := put (put m 4 (if good then 0 else 3)) 5 0
  let m := put (put (put (put (put (put m 6 code) 7 constants) 8 data) 9 guard) 10 stack) 11 last
  let m := lay m 0 0 262144 0
  if h : 0 < slots w then write m 0 0 262144 0 0 (row_inside h) else m

/-- Keeps the pages of one more range of RAM: the `n`th, from 0 on. -/
@[inline] def keep (m : Mem w) (n first last : UInt64) (h : 2048 ≤ w ∧ n < 256) : Mem w :=
  put ((m.set (1024 + n * 2) first (ram_inside h.1 h.2).2).set (1024 + n * 2 + 1) last
    (ram_inside h.1 h.2).1) 5 (n + 1)

/-- There is RAM here. -/
@[export lean_boot_mapping_ram]
def ram (w start length : UInt64) (m : Mem w) : Mem w :=
  let m := begin m
  let final := final start length
  if length = 0 then m
  else if final < start then put m 0 2
  else
    let n := word m 5
    if h : 2048 ≤ w ∧ n < 256 then
      let m := keep m n (start / 4096) (final / 4096 + 1) h
      let first := start / 4096 + (if start % 4096 = 0 then 0 else 1)
      let last := final / 4096 + (if final % 4096 = 4095 then 1 else 0)
      if word m 4 = 0 then
        if 134217728 < last then put m 0 2 else change m first last 4
      else put m 0 1
    else put (put m 4 3) 0 3

/-- Nobody may map this memory. -/
@[export lean_boot_mapping_hide]
def hide (w start length : UInt64) (m : Mem w) : Mem w :=
  let m := begin m
  let final := final start length
  if length = 0 then m
  else if final < start then put m 0 2
  else if 1 < word m 4 then put m 0 1
  else
    let last := final / 4096 + 1
    change (put m 4 1) (start / 4096) (if last ≤ 134217728 then last else 134217728) 0

/-- Leaves in word 0 whether registers are enough, and apart from RAM and the firmware. -/
def fit (m : Mem w) (start length least align : UInt64) : Mem w :=
  let final := final start length
  if length = 0 then put m 0 4
  else if length < least then put m 0 4
  else if start % align = 0 then
    if final < start then put m 0 2
    else
      let first := start / 4096
      let last := final / 4096 + 1
      if first < word m 11 && word m 6 < last then put m 0 5
      else
        let m := meets m first last
        if word m 14 = 0 then m else put m 0 5
  else put m 0 4

/-- Whether a device's registers may be used before the tables are. The answer is 0 if so. -/
@[export lean_boot_mapping_apart]
def apart (w start length least align : UInt64) (m : Mem w) : Mem w :=
  let m := begin m
  if word m 4 = 3 then put m 0 8 else fit m start length least align

/-- Maps the registers of a device. -/
@[export lean_boot_mapping_device]
def device (w start length least align : UInt64) (m : Mem w) : Mem w :=
  let m := begin m
  if word m 4 = 2 then
    let m := fit m start length least align
    if word m 0 = 0 then
      let last := final start length / 4096 + 1
      if 134217728 < last then put m 0 2 else change m (start / 4096) last 5
    else m
  else put m 0 1

/-- Gives the parts of the firmware their rights, once all is known to be in RAM. -/
def settle (m : Mem w) : Mem w :=
  let code := word m 6
  let constants := word m 7
  let data := word m 8
  let guard := word m 9
  let stack := word m 10
  let last := word m 11
  let m := cut (cut (cut (cut (cut (cut m code) constants) data) guard) stack) last
  if word m 0 = 0 then put (fill (fill (fill m code constants 2) constants data 3) guard stack 0) 4 2
  else m

/-- Places the firmware. The range is that of the device tree. -/
@[export lean_boot_mapping_place]
def place (w start length : UInt64) (m : Mem w) : Mem w :=
  let m := begin m
  if 1 < word m 4 then put m 0 1
  else
    let m := every m (word m 6) (word m 11) 3
    if word m 14 = 0 then put m 0 6
    else
      let final := final start length
      let first := start / 4096
      let last := final / 4096 + 1
      if length = 0 || final < start || 134217728 < last then put m 0 7
      else if first < word m 11 && word m 6 < last then put m 0 7
      else
        let m := every m first last 3
        if word m 14 = 0 then put m 0 7 else settle m

/-- Leaves in word 0 whether pages can be a program's. -/
def programs (m : Mem w) (start pages : UInt64) : Mem w :=
  if word m 4 = 2 then
    let first := start / 4096
    if start % 4096 = 0 && pages != 0 && pages ≤ 134217728 && first + pages ≤ 134217728 &&
        !(first < word m 11 && word m 6 < first + pages) then
      let m := every m first (first + pages) 0
      if word m 14 = 0 then put m 0 2 else m
    else put m 0 2
  else put m 0 1

/-- Makes sure that the use of these pages can be changed later. -/
@[export lean_boot_mapping_divide]
def divide (w start pages : UInt64) (m : Mem w) : Mem w :=
  let m := programs (begin m) start pages
  if word m 0 = 0 then cut (cut m (start / 4096)) (start / 4096 + pages) else m

/-- Gives pages of a program a use: an access from 1 to 4. -/
@[export lean_boot_mapping_permit]
def permit (w start pages a : UInt64) (m : Mem w) : Mem w :=
  let m := programs (begin m) start pages
  if word m 0 = 0 then
    if a = 0 || 4 < a then put m 0 2 else change m (start / 4096) (start / 4096 + pages) a
  else m

/-- Whether all of a range can be used in some way. The answer is 0 if so. -/
@[export lean_boot_mapping_usable]
def usable (w start length need : UInt64) (m : Mem w) : Mem w :=
  let m := begin m
  let final := final start length
  if length = 0 then m
  else if final < start || 134217728 < final / 4096 + 1 then put m 0 8
  else
    let m := every m (start / 4096) (final / 4096 + 1) need
    if word m 14 = 0 then put m 0 8 else m

end LeanBoot.Core.Mapping

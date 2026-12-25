-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Text

/-!
# FAT volumes and chains: the code that runs

The caller's words hold what is known of the volume, how far a chain was followed, and the
answer:

| Word | Holds |
|---|---|
| 0 | the status. Of `open`: 0 accepted, 1 refused. Of `follow`: 0 a run, 1 a part of the table, 2 finished, 3 refused |
| 1 to 3 | the bits of an entry of the table, the bytes of a sector, the sectors of a cluster |
| 4, 5 | where the table starts, and its sectors |
| 6, 7 | where the fixed root directory starts, and its sectors |
| 8, 9 | where the clusters start, and how many there are |
| 10 | the first cluster of FAT32's root directory |
| 11 | 1 for a directory, 0 for a file |
| 12 to 14 | the cluster that is looked at, how many come before it, and the first of its run |
| 15, 16 | the first byte still to be read, and the one after the last |
| 17 | 1 once everything was answered |
| 18 to 21 | a run: its first sector, its sectors, the bytes to leave out, the bytes that come then |
| 18 to 20 | a part of the table: its number, its first sector, its sectors |

`LeanBoot.Refinement.Fat` proves that this answers what `LeanBoot.Spec.Fat` says.
-/

namespace LeanBoot.Core.Fat

variable {n w : UInt64}

open Mem (word put)

/-- The number of 16 bits at `i`. -/
def pair (t : @& Input n) (i : UInt64) : UInt64 := t.half i

/-- The number of 32 bits at `i`. -/
def load (t : @& Input n) (i : UInt64) : UInt64 := t.word i

/-! ## The first sector -/

/-- Writes where everything is. -/
def record (m : Mem w) (bits sector each start size fixed rootSectors data clusters root : UInt64) :
    Mem w :=
  put (put (put (put (put (put (put (put (put (put (put m 0 0) 1 bits) 2 sector) 3 each) 4 start)
    5 size) 6 fixed) 7 rootSectors) 8 data) 9 clusters) 10 root

/-- Works out where everything is, and refuses what cannot be. -/
def shape (t : @& Input n) (blocks fats size total rootSectors data : UInt64) (m : Mem w) :
    Mem w :=
  let each := t.at 13
  let reserved := pair t 14
  let clusters := (total - data) / each
  let wide := pair t 22 = 0
  let bits := if wide then 32 else if clusters < 4085 then 12 else 16
  let flags := pair t 40
  let active := if wide ∧ 128 ≤ flags % 256 then flags % 16 else 0
  let root := if wide then load t 44 else 0
  if total ≤ blocks ∧ data ≤ total ∧ 0 < clusters ∧ active < fats ∧
      clusters < (if wide then 0xffffff5 else 65525) ∧
      (clusters + 2) * bits ≤ size * n * 8 ∧
      (if wide then rootSectors = 0 ∧ 2 ≤ root ∧ root < clusters + 2 else 0 < rootSectors) then
    record m bits n each (reserved + active * size) size (reserved + fats * size) rootSectors data
      clusters root
  else put m 0 1

/-- Whether a sector may have this size. -/
@[inline] def sectorSize (x : UInt64) : Bool := x = 512 || x = 1024 || x = 2048 || x = 4096

/-- Whether a cluster may have so many sectors. -/
@[inline] def clusterSize (x : UInt64) : Bool :=
  x = 1 || x = 2 || x = 4 || x = 8 || x = 16 || x = 32 || x = 64 || x = 128

/-- Reads the first sector of a volume that has so many. -/
def openVolume (t : @& Input n) (blocks : UInt64) (m : Mem w) : Mem w :=
  let bytes := 32 * pair t 17
  if sectorSize n = true ∧ pair t 11 = n ∧ pair t 510 = 0xaa55 ∧ clusterSize (t.at 13) = true ∧
      0 < pair t 14 ∧ bytes % n = 0 then
    let fats := t.at 16
    let size := if pair t 22 = 0 then load t 36 else pair t 22
    let total := if pair t 19 = 0 then load t 32 else pair t 19
    let rootSectors := bytes / n
    shape t blocks fats size total rootSectors (pair t 14 + fats * size + rootSectors) m
  else put m 0 1

/-! ## Chains -/

/-- What the table says of a cluster whose entry is at `place`. -/
def entry (t : @& Input n) (bits cluster place : UInt64) : UInt64 :=
  if bits = 32 then load t place &&& 0xfffffff
  else if bits = 16 then pair t place
  else if cluster % 2 = 1 then pair t place / 16 else pair t place % 4096

/-- The least entry that marks the end of a chain. -/
@[inline] def mark (bits : UInt64) : UInt64 :=
  if bits = 32 then 0xffffff8 else if bits = 16 then 0xfff8 else 0xff8

/-- Changes the place in the chain. -/
def move (m : Mem w) (cluster index first from_ finished : UInt64) : Mem w :=
  put (put (put (put (put m 12 cluster) 13 index) 14 first) 15 from_) 17 finished

/-- Answers the run up to a byte. -/
def run (m : Mem w) (to : UInt64) : Mem w :=
  let sector := word m 2
  let each := word m 3
  let from_ := word m 15
  let skip := from_ % sector
  let bytes := to - from_
  let start := word m 8 + (word m 14 - 2) * each + from_ % (each * sector) / sector
  put (put (put (put (put m 0 0) 18 start) 19 ((skip + bytes + sector - 1) / sector)) 20 skip) 21
    bytes

/-- Asks for a part of the table. -/
def ask (m : Mem w) (number : UInt64) : Mem w :=
  let one := 8192 / word m 2
  let left := word m 5 - number * one
  let first := word m 4 + number * one
  put (put (put (put m 0 1) 18 number) 19 first)
    20 (if one ≤ left then one else left)

/-- Goes to the next cluster, which the entry `next` names. -/
@[inline] def link (m : Mem w) (cluster index stop next : UInt64) : Round w :=
  if word m 11 = 1 ∧ mark (word m 1) ≤ next then .stop (move (run m stop) cluster index cluster stop 1)
  else if stop ≤ word m 15 then .again 0 (move m next (index + 1) next (word m 15) 0)
  else if next = cluster + 1 then .again 0 (move m next (index + 1) (word m 14) (word m 15) 0)
  else .stop (move (run m stop) next (index + 1) next stop 0)

/-- Looks at one cluster. The status is 3 before it. -/
@[inline] def look (t : @& Input n) (number : UInt64) (m : Mem w) : Round w :=
  let cluster := word m 12
  let index := word m 13
  let stop := (index + 1) * (word m 3 * word m 2)
  if word m 17 = 1 then .stop (put m 0 2)
  else if cluster < 2 ∨ word m 9 + 2 ≤ cluster then .stop m
  else if word m 11 = 1 ∧ 2097152 < stop then .stop m
  else if word m 11 ≠ 1 ∧ word m 16 ≤ stop then
    .stop (move (run m (word m 16)) cluster index cluster (word m 16) 1)
  else
    let place := cluster * word m 1 / 8
    if place / 8192 ≠ number then .stop (ask m (place / 8192))
    else link m cluster index stop (entry t (word m 1) cluster (place % 8192))

/-- Follows a chain to the next answer. -/
def follow (t : @& Input n) (number : UInt64) (m : Mem w) : Mem w :=
  loop 8388608 0 (put m 0 3) fun _ m => look t number m

/-- Starts to read. -/
def start (m : Mem w) (directory cluster index from_ to finished : UInt64) : Mem w :=
  move (put (put m 11 directory) 16 to) cluster index cluster from_ finished

/-- Starts to read a file. -/
def file (m : Mem w) (first size index cluster offset length : UInt64) : Mem w :=
  let first := first &&& 0xffffffff
  let cluster := cluster &&& 0xffffffff
  let size := size &&& 0xffffffff
  if size ≤ offset ∨ length = 0 then start m 0 first 0 0 0 1
  else
    let to := if size - offset ≤ length then size else offset + length
    if index ≤ offset / (word m 3 * word m 2) then start m 0 cluster index offset to 0
    else start m 0 first 0 offset to 0

/-! ## As the caller calls them -/

/-- Reads the first sector of a volume. -/
@[export lean_boot_fat_open]
def openCall (n w blocks : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (openVolume t blocks m)

/-- Starts to read a file. -/
@[export lean_boot_fat_file]
def fileCall (w first size index cluster offset length : UInt64) (m : Mem w) : Mem w :=
  file m first size index cluster offset length

/-- Starts to read a directory. -/
@[export lean_boot_fat_directory]
def directoryCall (w first : UInt64) (m : Mem w) : Mem w :=
  start m 1 (first &&& 0xffffffff) 0 0 0 0

/-- Goes on reading, with a part of the table. -/
@[export lean_boot_fat_follow]
def followCall (n w number : UInt64) (t : Input n) (m : Mem w) : Mem w :=
  Mem.after t (follow t number m)

end LeanBoot.Core.Fat

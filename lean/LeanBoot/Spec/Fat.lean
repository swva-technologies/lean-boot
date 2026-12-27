-- SPDX-License-Identifier: MIT
import LeanBoot.Promises.Spec

/-!
# FAT: what the core must answer

FAT12, FAT16 and FAT32, as Microsoft's "FAT: General Overview of On-Disk Format" (version 1.03)
describes them. Two questions are asked of a volume.

* `opened`: from its first sector, where everything is.
* `follow`: from a place in a chain of clusters, which sectors to read next. The allocation table
  is looked at through a window of 8 KiB. If the next link is not in it, the answer is which
  sectors to read for the one that has it.

Clusters that lie one after the other on the disk are answered as one run, however many they
are, so that they can be read in large requests.
-/

namespace LeanBoot.Spec.Fat

open LeanBoot.Fat (Volume)

/-- Where everything is in a volume. All places are sectors from its start. -/
structure Geometry where
  /-- The bits of an entry of the allocation table: 12, 16 or 32. -/
  bits : Nat
  /-- The bytes of a sector. -/
  sector : Nat
  /-- The sectors of a cluster. -/
  each : Nat
  /-- Where the allocation table starts. -/
  tableStart : Nat
  /-- How many sectors it has. -/
  tableSectors : Nat
  /-- Where the fixed root directory of FAT12 and FAT16 starts. -/
  rootStart : Nat
  /-- How many sectors that has. FAT32 has none. -/
  rootSectors : Nat
  /-- Where cluster 2, the first, starts. -/
  dataStart : Nat
  /-- How many clusters there are. -/
  clusters : Nat
  /-- The first cluster of FAT32's root directory, or 0. -/
  root : Nat
  deriving DecidableEq, Repr

/-- The sizes that the format allows for a sector. -/
def sectorSizes : List Nat := [512, 1024, 2048, 4096]

/-- The sectors that it allows for a cluster. -/
def clusterSizes : List Nat := [1, 2, 4, 8, 16, 32, 64, 128]

/-- Where everything is, if there are so many clusters after this place. -/
def shape (b : Bytes) (blocks fats fatSize total rootSectors dataStart : Nat) : Option Geometry :=
  let each := (b.byte 13).toNat
  let reserved := b.little 14 2
  let clusters := (total - dataStart) / each
  let wide := b.little 22 2 = 0
  let bits := if wide then 32 else if clusters < 4085 then 12 else 16
  -- FAT32 may name one of its tables as the only one that is kept.
  let active := if wide ∧ 128 ≤ b.little 40 2 % 256 then b.little 40 2 % 16 else 0
  let root := if wide then b.little 44 4 else 0
  if total ≤ blocks ∧ dataStart ≤ total ∧ 0 < clusters ∧ active < fats ∧
      clusters < (if wide then 0xffffff5 else 65525) ∧
      (clusters + 2) * bits ≤ fatSize * b.size * 8 ∧
      (wide → rootSectors = 0 ∧ 2 ≤ root ∧ root < clusters + 2) ∧ (¬ wide → 0 < rootSectors) then
    some {
      bits, each, clusters, root, rootSectors, dataStart
      sector := b.size
      tableStart := reserved + active * fatSize
      tableSectors := fatSize
      rootStart := reserved + fats * fatSize }
  else none

/-- Reads the first sector of a volume that has so many. A sector has to be a block of the
device. -/
def opened (blocks : Nat) (b : Bytes) : Option Geometry :=
  let fats := (b.byte 16).toNat
  let fatSize := if b.little 22 2 = 0 then b.little 36 4 else b.little 22 2
  let total := if b.little 19 2 = 0 then b.little 32 4 else b.little 19 2
  let rootBytes := 32 * b.little 17 2
  let rootSectors := rootBytes / b.size
  if b.size ∈ sectorSizes ∧ b.little 11 2 = b.size ∧ b.little 510 2 = 0xaa55 ∧
      (b.byte 13).toNat ∈ clusterSizes ∧ 0 < b.little 14 2 ∧ rootBytes % b.size = 0 then
    shape b blocks fats fatSize total rootSectors
      (b.little 14 2 + fats * fatSize + rootSectors)
  else none

/-! ## The allocation table -/

/-- Where the entry of a cluster is in the table. -/
def Geometry.at_ (g : Geometry) (cluster : Nat) : Nat := cluster * g.bits / 8

/-- What an entry says, from the bytes at its place. -/
def Geometry.entry (g : Geometry) (cluster : Nat) (b : Bytes) (place : Nat) : Nat :=
  if g.bits = 32 then b.little place 4 % 2 ^ 28
  else if g.bits = 16 then b.little place 2
  else if cluster % 2 = 1 then b.little place 2 / 16 else b.little place 2 % 4096

/-- Whether an entry marks the end of a chain. -/
def Geometry.isEnd (g : Geometry) (entry : Nat) : Bool :=
  (if g.bits = 32 then 0xffffff8 else if g.bits = 16 then 0xfff8 else 0xff8) ≤ entry

/-- The bytes of a cluster. -/
def Geometry.cluster (g : Geometry) : Nat := g.each * g.sector

/-- The volume, in the terms of the promises, if these are its bytes. -/
def Geometry.volume (g : Geometry) (blocks : Nat) (byte : Nat → UInt8) : Volume where
  sectors := blocks
  sectorSize := g.sector
  dataStart := g.dataStart
  rootStart := g.rootStart
  rootSize := g.rootSectors * g.sector
  clusters := g.clusters
  clusterSize := g.cluster
  table c := g.entry c ⟨0, byte⟩ (g.tableStart * g.sector + g.at_ c)
  isEnd := g.isEnd
  byte

/-! ## Chains -/

/-- The bytes of the table that are looked at together. -/
def window : Nat := 8192

/-- What is read of a chain, and how far that is. -/
structure Walk where
  /-- Whether this is a directory: it is read to the end of its chain. -/
  directory : Bool
  /-- The cluster that is looked at. -/
  cluster : Nat
  /-- How many come before it. -/
  index : Nat
  /-- The first cluster of the run that it is in. -/
  first : Nat
  /-- The first byte that is still to be read, counted from the start of the chain. -/
  from_ : Nat
  /-- The byte after the last one to read, for a file. -/
  to : Nat
  /-- Whether everything was answered. -/
  finished : Bool
  deriving DecidableEq, Repr

/-- Sectors to read, and which bytes of them are meant. -/
structure Run where
  /-- The first sector. -/
  sector : Nat
  /-- How many. -/
  count : Nat
  /-- How many bytes to leave out at the start. -/
  skip : Nat
  /-- How many bytes come then. -/
  bytes : Nat
  deriving DecidableEq, Repr

/-- What to do next. -/
inductive Next where
  /-- Read this run, which comes next, and go on from there. -/
  | run (r : Run) (go : Walk)
  /-- Read these sectors of the table, which are window `number`, and go on with it. -/
  | table (number first count : Nat) (go : Walk)
  /-- Nothing. Everything was read. -/
  | finished (at_ : Walk)
  /-- Give up. The chain leaves the volume, ends too early, or is too long. -/
  | refused
  deriving DecidableEq, Repr

/-- The most bytes of a directory. -/
def directoryMost : Nat := 2 ^ 21

/-- The run up to a byte. It starts at `from_`, which is in cluster `first` or after it. -/
def Geometry.run (g : Geometry) (k : Walk) (to : Nat) : Run :=
  let skip := k.from_ % g.sector
  { sector := g.dataStart + (k.first - 2) * g.each + k.from_ % g.cluster / g.sector
    count := (skip + (to - k.from_) + g.sector - 1) / g.sector
    skip
    bytes := to - k.from_ }

/-- Follows a chain, looking at `most` clusters at most. `number` is which window of the table
the bytes are. -/
def Geometry.follow (g : Geometry) (number : Nat) (table : Bytes) : (most : Nat) → Walk → Next
  | 0, _ => .refused
  | most + 1, k =>
    let stop := (k.index + 1) * g.cluster
    if k.finished then .finished k
    else if k.cluster < 2 ∨ g.clusters + 2 ≤ k.cluster then .refused
    else if k.directory ∧ directoryMost < stop then .refused
    else if ¬ k.directory ∧ k.to ≤ stop then
      .run (g.run k k.to) { k with from_ := k.to, first := k.cluster, finished := true }
    else
      let place := g.at_ k.cluster
      if place / window ≠ number then
        .table (place / window) (g.tableStart + place / window * (window / g.sector))
          (min (window / g.sector) (g.tableSectors - place / window * (window / g.sector))) k
      else
        let next := g.entry k.cluster table (place % window)
        if k.directory ∧ g.isEnd next then
          .run (g.run k stop) { k with from_ := stop, first := k.cluster, finished := true }
        else if stop ≤ k.from_ then
          g.follow number table most { k with cluster := next, index := k.index + 1, first := next }
        else if next = k.cluster + 1 then
          g.follow number table most { k with cluster := next, index := k.index + 1 }
        else .run (g.run k stop)
          { k with cluster := next, index := k.index + 1, first := next, from_ := stop }

/-- No chain that is read has more clusters: fewer than 2^32 bytes, in clusters of 512 or more. -/
def links : Nat := 2 ^ 23

/-- Starts to read a file: `length` bytes from `offset` on, or as many as there are. A place in
its chain that was reached before spares the way there, if it is not too far. Clusters and the
size are numbers of 32 bits. -/
def Geometry.file (g : Geometry) (first size index cluster offset length : Nat) : Walk :=
  let first := first % 2 ^ 32
  let cluster := cluster % 2 ^ 32
  let size := size % 2 ^ 32
  let to := min (offset + length) size
  if to ≤ offset then ⟨false, first, 0, first, 0, 0, true⟩
  else if index ≤ offset / g.cluster then ⟨false, cluster, index, cluster, offset, to, false⟩
  else ⟨false, first, 0, first, offset, to, false⟩

/-- Starts to read a directory, all of it. -/
def directory (first : Nat) : Walk := ⟨true, first % 2 ^ 32, 0, first % 2 ^ 32, 0, 0, false⟩

end LeanBoot.Spec.Fat

-- SPDX-License-Identifier: MIT
import LeanBoot

/-!
# Small checks of the definitions the promises use

A promise is only as good as the definitions it is written in. These run them on
values known from elsewhere. The build fails if one is wrong.
-/

namespace LeanBootAudit

open LeanBoot

/-- A list as bytes. -/
def bytesOf (l : List UInt8) : Bytes := ⟨l.length, fun i => l[i]?.getD 0⟩

-- The published check value of CRC-32, and the checksum of nothing.
#guard Partition.crc32 "123456789".toUTF8.toList = 0xcbf43926
#guard Partition.crc32 [] = 0

/-- The hash of a text. -/
def sha256 (text : String) : List UInt32 := (LeanSha256.Spec.digest text.toUTF8.toList).words

-- NIST's examples of SHA-256: of one block, of two, and of messages of no bytes and of 112.
#guard sha256 "abc" =
  [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad]
#guard sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" =
  [0x248d6a61, 0xd20638b8, 0xe5c02693, 0x0c3e6039, 0xa33ce459, 0x64ff2167, 0xf6ecedd4, 0x19db06c1]
#guard sha256 "" =
  [0xe3b0c442, 0x98fc1c14, 0x9afbf4c8, 0x996fb924, 0x27ae41e4, 0x649b934c, 0xa495991b, 0x7852b855]
#guard sha256 ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn" ++
    "hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu") =
  [0xcf5b16a7, 0x78af8380, 0x036ce59e, 0x7b049237, 0x0b249b11, 0xe8f07a51, 0xafac4503, 0x7afee9d1]

/-- A list of two hashes, with the bytes that its type and its sizes have in UEFI's tables. -/
def twoHashes : Bytes := bytesOf ([0x26, 0x16, 0xc4, 0xc1, 0x4c, 0x50, 0x92, 0x40, 0xac, 0xa9, 0x41, 0xf9,
  0x36, 0x93, 0x43, 0x28, 124, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0] ++ List.replicate 16 9 ++
  List.replicate 32 1 ++ List.replicate 16 9 ++ List.replicate 32 2)

#guard Spec.HashList.hashes twoHashes = [List.replicate 32 1, List.replicate 32 2]
#guard Spec.HashList.allows twoHashes (List.replicate 32 2)
#guard ¬ Spec.HashList.allows twoHashes (List.replicate 32 9)
#guard ¬ Spec.HashList.allows ⟨123, twoHashes.byte⟩ (List.replicate 32 1)

-- Both byte orders.
#guard (bytesOf [0x12, 0x34, 0x56, 0x78]).little 0 4 = 0x78563412
#guard (bytesOf [0x12, 0x34, 0x56, 0x78]).big 0 4 = 0x12345678

-- The GPT signature is the text `EFI PART`.
#guard (bytesOf "EFI PART".toUTF8.toList).little 0 8 = 0x5452415020494645

-- A device tree of 0x48 bytes states that at offset 4.
#guard DeviceTree.statedSize (bytesOf [0xd0, 0x0d, 0xfe, 0xed, 0, 0, 0, 0x48]) = 0x48

/-- A GPT header block of 512 bytes with one 128-byte entry, both checksums made by
Python's `zlib.crc32`. -/
def sampleHeader : Bytes := bytesOf <|
  "EFI PART".toUTF8.toList ++ [0, 0, 1, 0, 92, 0, 0, 0] ++ [57, 236, 51, 63] ++ [0, 0, 0, 0] ++
    [1, 0, 0, 0, 0, 0, 0, 0] ++ [99, 0, 0, 0, 0, 0, 0, 0] ++ [34, 0, 0, 0, 0, 0, 0, 0] ++
    [66, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 16 7 ++ [2, 0, 0, 0, 0, 0, 0, 0] ++
    [1, 0, 0, 0] ++ [128, 0, 0, 0] ++ [15, 152, 250, 229] ++ List.replicate 420 0

/-- The sample's one entry. -/
def sampleEntries : Bytes := bytesOf (List.replicate 128 9)

/-- Two GPT entries, the first unused and the second for blocks 40 to 49. -/
def twoEntries : Bytes := bytesOf <|
  List.replicate 128 0 ++ List.replicate 32 5 ++ [40, 0, 0, 0, 0, 0, 0, 0] ++
    [49, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 80 0

-- The unused entry is passed over, and the last block belongs to the partition.
#guard (Partition.GptCopy.partitions
  ⟨bytesOf (List.replicate 80 0 ++ [2, 0, 0, 0, 128, 0, 0, 0]), twoEntries⟩) = [⟨40, 10⟩]

-- An MBR whose second entry is a Linux partition of 5 blocks at block 2048.
#guard Partition.mbrPartitions (bytesOf (List.replicate 462 0 ++
  [0, 0, 0, 0, 0x83, 0, 0, 0, 0, 8, 0, 0, 5, 0, 0, 0] ++ List.replicate 34 0)) = [⟨2048, 5⟩]

/-- The sample as a copy of a GPT. -/
def sample : Partition.GptCopy := ⟨sampleHeader, sampleEntries⟩

-- The two checksums cover what the definitions say they cover.
#guard sampleHeader.size = 512
#guard (Partition.crc32 sample.checksummed).toNat = sampleHeader.little 16 4
#guard (Partition.crc32 (sampleEntries.slice 0 sampleEntries.size)).toNat = sampleHeader.little 88 4

-- `BootNext` comes first, then `BootOrder`, then the fallback on each disk.
#guard (BootOrder.Settings.mk (some 7) [3, 1] 2).attempts =
  [.option 7, .option 3, .option 1, .fallback 0, .fallback 1]

/-- A volume whose cluster 2 leads to 3 and 3 back to 2. -/
def circle : Fat.Volume :=
  { sectors := 100, sectorSize := 512, dataStart := 10, rootStart := 0, rootSize := 0
    clusters := 2, clusterSize := 512, table := fun c => if c = 2 then 3 else 2
    isEnd := fun _ => false, byte := fun _ => 0 }

-- A circle has chains of any length, so nothing in the disk itself stops a walk.
example : circle.Chain 2 [2, 3, 2, 3] :=
  .next ⟨by decide, by decide⟩ (.next ⟨by decide, by decide⟩
    (.next ⟨by decide, by decide⟩ (.one ⟨by decide, by decide⟩)))

-- Cluster 3 is the second one, so it starts a cluster after the data does.
#guard circle.place 3 7 = 10 * 512 + 512 + 7

/-! Ways to break a promise while reporting that all is well. Each is refuted from the
list it belongs to. -/

/-- A partition table with an overlap, or any other broken promise, whose bad entries are
quietly left out. -/
example (read : Partition.Disk → Partition.Reads → Option Partition.Table)
    (h : Partition.Promise read) (disk : Partition.Disk) (reads : Partition.Reads)
    (table : Partition.Table) (ht : read disk reads = some table) :
    (reads.listed table.source).Pairwise Span.Apart :=
  h.listed_right disk reads table ht ▸ h.partitions_apart disk reads table ht

/-- A root directory made up out of nothing. -/
example (directory : Fat.Volume → Nat → Option Fat.Read) :
    ¬ Fat.DirectoryPromise directory fun _ => some ⟨[1], [], 0⟩ := fun h =>
  absurd (h.root_right circle _ rfl).1 (by decide)

/-- Memory services that refuse every call as if boot services had ended. -/
example (m : MemoryMap.Machine) (mem : MemoryMap.Memory) (s : m.State) (h : MemoryMap.Promise m)
    (hs : m.start mem s) (call : MemoryMap.Call) :
    (m.step s call).2 ≠ .refused .ended :=
  (h.ended_refuses mem s call (.start hs)).2 (h.starts_empty mem s hs).1

/-- Memory services that hand out a page of the firmware's own. -/
example (m : MemoryMap.Machine) (mem : MemoryMap.Memory) (s : m.State)
    (h : MemoryMap.Promise m) (hs : Reachable (m.start mem) m.step s) (call : MemoryMap.Call)
    (a : Nat) (ha : (m.step s call).2 = .block a) (x : Nat)
    (hx : Span.Holds ⟨a, call.wants⟩ x) : ¬ ∃ r ∈ mem.own, r.Holds (x / 4096) := fun ho =>
  have hk := h.own_kept mem s _ hs ho
  ((h.handed_out_once mem s call a hs ha).2.2 x hx).2.elim hk.1 hk.2.1

/-- A refused request that brings a completed one back. -/
example (m : Virtqueue.Machine) (pool : Span) (s : m.State) (h : Virtqueue.Promise m)
    (hs : Reachable (m.start pool) m.step s) (buffers : List Span) (writable : Nat)
    (hn : (m.submit s buffers writable).2 = none) (r : Virtqueue.Request)
    (hr : r ∉ m.pending s) : r ∉ m.pending (m.submit s buffers writable).1 := by
  rw [(h.refused_unchanged pool s hs).2 buffers writable hn]; exact hr

/-- A store that accepts a value larger than itself. -/
example {Name : Type} (m : Variables.Machine Name) (s : m.State) (h : Variables.Promise m)
    (hs : Reachable m.start m.step s) (name : Name) (value : Variables.Value)
    (hv : m.capacity < value.data.length) : (m.step s (.write name value)).2 = false := by
  refine Bool.eq_false_iff.mpr fun ha => ?_
  have hw := h.within_size _ [name] (.step (.write name value) hs) (by simp)
  have hne : value.data ≠ [] := by intro h0; simp [h0] at hv
  simp only [List.map_cons, List.map_nil, h.reads_last_write s name value hs ha, ite_eq_right hne,
    Option.map_some, Option.getD_some, List.sum_cons, List.sum_nil] at hw
  omega

/-- A firmware that takes every copy for a whole one, and reads the damage. -/
example {Name : Type} (m : SavedVariables.Machine Name) (d : SavedVariables.Disk) (s : m.Store)
    (h : SavedVariables.Promise m) (copy : SavedVariables.Copy)
    (hd : m.load (d.put (m.save (m.load d).2 s).1 copy) ≠ m.load d) : m.good copy = true := by
  cases hg : m.good copy with
  | true => rfl
  | false => exact absurd (h.cut_keeps d s copy hg) hd

/-- A firmware that writes to a disk with something else on it, as if the disk were blank. -/
example {Name : Type} (m : SavedVariables.Machine Name) (h : SavedVariables.Promise m) :
    m.kind (bytesOf [0, 1]) ≠ .blank := fun hk =>
  absurd ((h.blank_right _).mp hk 1 (by decide)) (by decide)

/-- A load option with nothing in it that is started all the same. -/
example : ¬ LoadOption.Promise fun _ => some (⟨0, 0⟩, ⟨0, 0⟩) := fun h =>
  absurd (h.path_ends (bytesOf []) _ _ rfl).1 (by decide)

/-- A hash that covers nothing of a program. -/
example : ¬ SecureBoot.Promise (fun file => some ⟨[], file⟩) (fun _ _ => false) := fun h => by
  have := h.same_program (bytesOf []) (bytesOf [1]) _ _ rfl rfl rfl
  exact absurd (congrArg Bytes.size this) (by decide)

/-- A list that allows every hash. -/
example (check : Bytes → Option SecureBoot.Checked) : ¬ SecureBoot.Promise check (fun _ _ => true) := fun h =>
  absurd ((h.allows_right (bytesOf []) []).mp rfl).1 (by decide)

/-- A reader of packages that takes any list, and finds no package in it. -/
example : ¬ Hii.Promise
    ⟨fun _ => true, fun _ _ => none, fun _ _ _ _ _ => none, fun _ => none, fun _ _ => none,
      fun _ _ => none, fun _ _ => none, fun _ => none, fun _ _ _ => none⟩ := fun h =>
  absurd (h.good_right (bytesOf [1]) rfl).1 (by decide)

end LeanBootAudit

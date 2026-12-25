-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Crc32
import LeanBoot.Refinement.Partition.Calls
import LeanBoot.Refinement.Partition.Listed

/-!
# Partition tables: the core keeps its promises

`sizer`, `headers`, `lister` and `classics` are the four linked calls beside their
specification, and `reading` is what the firmware does with them and with the checksums of
`LeanBoot.Core.Crc32` to find the partitions of a disk.
-/

namespace LeanBoot.Core.Partition

open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Partition (Disk GptCopy Reads Source Table)
open LeanBoot.Spec.Partition (Entry Header Refusal)
open Rows

-- Otherwise Lean may try to compute them, where it only has to see that two of them are the same.
attribute [local irreducible] headerSize header gpt mbr Spec.Partition.header Spec.Partition.gpt
  Spec.Partition.mbr Spec.Partition.headerSize

/-- The rounds that were counted. It has a name of its own so that Lean's kernel, when it compares
two of these, does not work out the memory. -/
def spent {w : UInt64} (m : Mem w) : Nat := m.rounds

theorem spent_eq {w : UInt64} (m : Mem w) : m.rounds = spent m := rfl

theorem after_eq {n w : UInt64} (t : Input n) (m : Mem w) : Mem.after t m = m := rfl

/-- The words after a block was asked for the size of its header. -/
def asked (s : Sizes) (block : Nat → UInt8) (earlier : Nat → UInt64) : Mem s.words :=
  sizeCall s.bytes s.words (input s.bytes block) (s.mem earlier)

/-- What the call `lean_boot_gpt_size` answers. -/
noncomputable def sized (s : Sizes) (block : Nat → UInt8) (earlier : Nat → UInt64) : Option Nat :=
  let size := (asked s block earlier).read 0
  if size = 0 then none else some size.toNat

theorem sized_did (s : Sizes) (block : Nat → UInt8) (earlier : Nat → UInt64) :
    sized s block earlier = Spec.Partition.headerSize (bytes s.bytes.toNat block) := by
  have h := headerSize_eq (input s.bytes block)
  rw [input_view] at h
  simp only [sized, asked, sizeCall, after_eq, Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.zero_mod, ite_true]
  by_cases z : headerSize (input s.bytes block) = 0
  · rw [ite_eq_left z, h.2.mp z]
  · rw [ite_eq_right z, h.1]
    cases x : Spec.Partition.headerSize (bytes s.bytes.toNat block) with
    | none => exact absurd (h.2.mpr x) z
    | some _ => rfl

theorem sized_rounds (s : Sizes) (block : Nat → UInt8) (earlier : Nat → UInt64) :
    spent (asked s block earlier) = 0 := by
  unfold asked sizeCall; rw [after_eq, ← spent_eq, Mem.rounds_put]; rfl

/-- The linked call `lean_boot_gpt_size` beside its specification. Its input is the block and
what the words held before. -/
noncomputable abbrev sizer :
    LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64)) (Option Nat) where
  specification s i := Spec.Partition.headerSize (bytes s.bytes.toNat i.1)
  running s i := sized s i.1 i.2
  rounds s i := spent (asked s i.1 i.2)
  budget _ := 0

theorem sizer_kept : sizer.Promise where
  equal s i := sized_did s i.1 i.2
  bounded s i := Nat.le_of_eq (sized_rounds s i.1 i.2)

/-- What is asked of a block that may be a GPT header. -/
structure Question where
  /-- The block. -/
  block : Nat → UInt8
  /-- What the words held before. -/
  earlier : Nat → UInt64
  /-- How many blocks the disk has. -/
  blocks : UInt64
  /-- Which block it is. -/
  lba : UInt64
  /-- Its checksum. -/
  checksum : UInt64

/-- What the core must answer to it. -/
def Question.answer (s : Sizes) (q : Question) : Except Refusal Header :=
  Spec.Partition.header (room s.words) q.blocks.toNat q.lba.toNat q.checksum.toNat
    (bytes s.bytes.toNat q.block)

/-- The words after a header was read. -/
def headed (s : Sizes) (q : Question) : Mem s.words :=
  headerCall s.bytes s.words q.blocks q.lba q.checksum (input s.bytes q.block) (s.mem q.earlier)

theorem headed_did (s : Sizes) (q : Question) :
    outcome (headed s q) (told (headed s q)) = q.answer s ∧
      ((headed s q).read 0 = 0 → Ready (headed s q)) ∧ spent (headed s q) = 0 := by
  have h := header_did (input s.bytes q.block) q.blocks q.lba q.checksum (s.mem q.earlier)
  rw [input_view] at h
  have e : headed s q = header (input s.bytes q.block) q.blocks q.lba q.checksum
    (s.mem q.earlier) := by unfold headed headerCall; rw [after_eq]
  rw [← e, spent_eq (headed s q)] at h
  unfold Question.answer
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- The linked call `lean_boot_gpt_header` beside its specification. -/
noncomputable abbrev headers : LeanBoot.Core Sizes Question (Except Refusal Header) where
  specification s q := q.answer s
  running s q := outcome (headed s q) (told (headed s q))
  rounds s q := spent (headed s q)
  budget _ := 0

theorem headers_kept : headers.Promise where
  equal s q := (headed_did s q).1
  bounded s q := Nat.le_of_eq (headed_did s q).2.2

/-- What the entries are read from, after a header. -/
structure Rest where
  /-- How many bytes. -/
  size : UInt64
  /-- The bytes. -/
  entries : Nat → UInt8
  /-- Their checksum. -/
  checksum : UInt64

/-- What the core must answer after a header. -/
def Rest.answer (s : Sizes) (q : Question) (r : Rest) : Except Refusal (List Entry) :=
  (q.answer s).bind (Spec.Partition.gpt · r.checksum.toNat (bytes r.size.toNat r.entries))

/-- The words after the entries were read too. -/
def entered (s : Sizes) (q : Question) (r : Rest) : Mem s.words :=
  entriesCall r.size s.words r.checksum (input r.size r.entries) (headed s q)

/-- What the call `lean_boot_gpt_entries` answers after the one before it. -/
noncomputable def listed (s : Sizes) (q : Question) (r : Rest) : Except Refusal (List Entry) :=
  outcome (entered s q r) (rows (entered s q r) (told (headed s q)).count)

theorem entered_did (s : Sizes) (q : Question) (r : Rest) : listed s q r = r.answer s q ∧
    spent (entered s q r) ≤ room s.words * room s.words + room s.words := by
  obtain ⟨h1, h2, h3⟩ := headed_did s q
  have g := gpt_did (input r.size r.entries) r.checksum h2
  have e : entered s q r = gpt (input r.size r.entries) r.checksum (headed s q) := by
    unfold entered entriesCall; rw [after_eq]
  rw [← e, input_view, h1, spent_eq (headed s q), h3, Nat.zero_add,
    spent_eq (entered s q r)] at g
  exact g

/-- The linked call `lean_boot_gpt_entries` beside its specification. Its input is that of the
call before it, for the header, and its own. -/
noncomputable abbrev lister :
    LeanBoot.Core Sizes (Question × Rest) (Except Refusal (List Entry)) where
  specification s i := i.2.answer s i.1
  running s i := listed s i.1 i.2
  rounds s i := spent (entered s i.1 i.2)
  budget s := room s.words * room s.words + room s.words

theorem lister_kept : lister.Promise where
  equal s i := (entered_did s i.1 i.2).1
  bounded s i := (entered_did s i.1 i.2).2

/-- The words after block 0 was read as an MBR. -/
def divided (s : Sizes) (block : Nat → UInt8) (earlier : Nat → UInt64) (blocks : UInt64) :
    Mem s.words :=
  mbrCall s.bytes s.words blocks (input s.bytes block) (s.mem earlier)

/-- What the call `lean_boot_mbr` answers. -/
noncomputable def classic (s : Sizes) (block : Nat → UInt8) (earlier : Nat → UInt64)
    (blocks : UInt64) : Except Refusal (List Entry) :=
  outcome (divided s block earlier blocks) (rows (divided s block earlier blocks) 4)

theorem divided_did (s : Sizes) (block : Nat → UInt8) (earlier : Nat → UInt64)
    (blocks : UInt64) : classic s block earlier blocks =
      Spec.Partition.mbr (room s.words) blocks.toNat (bytes s.bytes.toNat block) ∧
      spent (divided s block earlier blocks) ≤ 20 := by
  have g := mbr_did (input s.bytes block) blocks (s.mem earlier)
  have e : divided s block earlier blocks = mbr (input s.bytes block) blocks (s.mem earlier) := by
    unfold divided mbrCall; rw [after_eq]
  rw [← e, input_view, show (s.mem earlier).rounds = 0 from rfl, Nat.zero_add,
    spent_eq (divided s block earlier blocks)] at g
  exact g

/-- The linked call `lean_boot_mbr` beside its specification. Its input is the block, what the
words held before, and the size of the disk. -/
noncomputable abbrev classics :
    LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64) × UInt64) (Except Refusal (List Entry))
    where
  specification s i :=
    Spec.Partition.mbr (room s.words) i.2.2.toNat (bytes s.bytes.toNat i.1)
  running s i := classic s i.1 i.2.1 i.2.2
  rounds s i := spent (divided s i.1 i.2.1 i.2.2)
  budget _ := 20

theorem classics_kept : classics.Promise where
  equal s i := (divided_did s i.1 i.2.1 i.2.2).1
  bounded s i := (divided_did s i.1 i.2.1 i.2.2).2

/-! ## What the promises for partitions ask -/

/-- The words a caller hands over, and what they hold before each call. -/
structure Room where
  /-- How many words. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat
  /-- What they held. -/
  earlier : Nat → UInt64

/-- Hands over so many bytes. -/
def Room.sizes (r : Room) (bytes : Nat) : Sizes := ⟨UInt64.ofNat bytes, r.words, r.enough⟩

/-- A piece of some bytes. -/
def piece (b : Bytes) (start length : Nat) : Bytes := ⟨length, fun i => b.byte (start + i)⟩

/-- Reads one copy of a GPT, by the running code: the size of the header, its checksum, the
header, the checksum of the entries, and the entries. -/
noncomputable def running (r : Room) (disk : Disk) (lba : Nat) (c : GptCopy) :
    Except Refusal (List Entry) :=
  let s := r.sizes c.header.size
  match sized s c.header.byte r.earlier with
  | none => .error .invalid
  | some size =>
    let checksum := Crc32.checksum [piece c.header 0 16, ⟨4, fun _ => 0⟩,
      piece c.header 20 (size - 20)]
    listed s ⟨c.header.byte, r.earlier, UInt64.ofNat disk.blocks, UInt64.ofNat lba,
      checksum⟩ ⟨UInt64.ofNat c.entries.size, c.entries.byte, Crc32.checksum [c.entries]⟩

/-- What can be handed over: whole blocks, and nothing of 2^64 bytes. -/
structure Fits (disk : Disk) (r : Reads) : Prop where
  /-- The device numbers its blocks with 64 bits. -/
  blocks : disk.blocks < 2 ^ 64
  /-- And so it does with the bytes of a block. -/
  blockSize : disk.blockSize < 2 ^ 64
  /-- Block 0 was read. -/
  mbr : r.mbr.size < 2 ^ 64
  /-- A whole block was read for the first header. -/
  primary : r.primary.header.size = disk.blockSize
  /-- And its entries are in memory. -/
  primaryEntries : r.primary.entries.size < 2 ^ 64
  /-- A whole block was read for the second. -/
  backup : r.backup.header.size = disk.blockSize
  /-- And its entries are in memory. -/
  backupEntries : r.backup.entries.size < 2 ^ 64

open Classical in
/-- What the firmware makes of a disk, by the running code. -/
noncomputable def found (r : Room) (disk : Disk) (reads : Reads) :
    Option (Source × List Entry) :=
  if Fits disk reads then
    match running r disk 1 reads.primary with
    | .ok l => some (.primary, l)
    | .error .refused => none
    | .error .invalid => match classic (r.sizes reads.mbr.size) reads.mbr.byte r.earlier
        (UInt64.ofNat disk.blocks) with
      | .ok l => some (.mbr, l)
      | .error .refused => none
      | .error .invalid => match running r disk (disk.blocks - 1) reads.backup with
        | .ok l => some (.backup, l)
        | .error _ => none
  else none

/-- The partitions among the entries. -/
noncomputable def reading (r : Room) (disk : Disk) (reads : Reads) : Option Table :=
  (found r disk reads).map fun a => ⟨a.1, Spec.Partition.spans a.2⟩

theorem bytes_inside {n : Nat} {byte : Nat → UInt8} {p k : Nat} (h : p + k ≤ n) :
    (bytes n byte).slice p k = (Bytes.mk n byte).slice p k := by
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  simp only [bytes]
  rw [ite_eq_left (by omega)]

/-- Bytes from memory are zero after their end, as the promises let them be anything. -/
def closed (b : Bytes) : Bytes := bytes b.size b.byte

/-- A copy as it is in memory. -/
def closedCopy (c : GptCopy) : GptCopy := ⟨closed c.header, closed c.entries⟩

theorem running_eq (r : Room) (disk : Disk) (lba : Nat) (c : GptCopy) (hb : disk.blocks < 2 ^ 64)
    (hl : lba < 2 ^ 64) (hh : c.header.size < 2 ^ 64) (he : c.entries.size < 2 ^ 64) :
    running r disk lba c = Spec.Partition.copy (room r.words) disk lba (closedCopy c) := by
  have n : ∀ {x : Nat}, x < 2 ^ 64 → (UInt64.ofNat x).toNat = x := fun h => by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  have ent : Crc32.checksum [c.entries] =
      (LeanBoot.Partition.crc32 ((closed c.entries).slice 0 c.entries.size)).toUInt64 := by
    rw [Crc32.checksum_eq (by simpa using he)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, closed]
    rw [bytes_inside (by omega)]
  unfold running Spec.Partition.copy
  dsimp only
  simp only [sized_did, (entered_did _ _ _).1, ent, Rest.answer, Question.answer]
  simp only [Room.sizes, n hh, n he, n hb, n hl, closedCopy]
  cases x : Spec.Partition.headerSize (bytes c.header.size c.header.byte) with
  | none =>
    have : ∀ sum, Spec.Partition.header (room r.words) disk.blocks lba sum (closed c.header) =
        .error .invalid := fun sum => by
        unfold Spec.Partition.header; exact ite_eq_left (.inl x)
    rw [this]; rfl
  | some size =>
    unfold Spec.Partition.headerSize at x
    split at x
    case isFalse => cases x
    next g =>
      cases x
      have sum : Crc32.checksum [piece c.header 0 16, ⟨4, fun _ => 0⟩,
          piece c.header 20 ((bytes c.header.size c.header.byte).little 12 4 - 20)] =
          (LeanBoot.Partition.crc32 (GptCopy.checksummed ⟨closed c.header, closed c.entries⟩)).toUInt64 := by
        have g3 : (bytes c.header.size c.header.byte).little 12 4 ≤ c.header.size := g.2.2
        have g2 := g.2.1
        have small : (bytes c.header.size c.header.byte).little 12 4 - 20 < 2 ^ 64 := by omega
        rw [Crc32.checksum_eq (by simpa [piece] using small)]
        unfold GptCopy.checksummed closed
        simp only
        generalize (bytes c.header.size c.header.byte).little 12 4 = size at g2 g3
        rw [bytes_inside (by omega), bytes_inside (by omega)]
        congr 2
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
        simp [Bytes.slice, piece, List.range_succ]
      dsimp only
      rw [sum]
      simp only [UInt32.toNat_toUInt64]
      rfl

theorem found_eq (r : Room) (disk : Disk) (reads : Reads) (f : Fits disk reads) :
    found r disk reads = Spec.Partition.table (room r.words) disk
      ⟨closed reads.mbr, closedCopy reads.primary, closedCopy reads.backup⟩ := by
  have hs := f.blockSize
  have hb := f.blocks
  unfold found Spec.Partition.table
  rw [ite_eq_left f, running_eq r disk 1 _ hb (by decide) (by rw [f.primary]; exact hs)
    f.primaryEntries, running_eq r disk _ _ hb (by omega) (by rw [f.backup]; exact hs)
    f.backupEntries, (divided_did _ _ _ _).1]
  simp only [Room.sizes, UInt64.toNat_ofNat', Nat.mod_eq_of_lt f.mbr,
    Nat.mod_eq_of_lt hb]
  rfl

/-! ## Memory and disk -/

theorem closed_byte {b : Bytes} {p : Nat} (h : p < b.size) : (closed b).byte p = b.byte p :=
  ite_eq_left h

theorem closed_little {b : Bytes} (k : Nat) : ∀ p, p + k ≤ b.size →
    (closed b).little p k = b.little p k := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro p h
    rw [Bytes.little, Bytes.little, closed_byte (by omega), ih (p + 1) (by omega)]

theorem closed_checksummed {c : GptCopy} (h0 : 92 ≤ c.header.little 12 4)
    (h : c.header.little 12 4 ≤ c.header.size) : (closedCopy c).checksummed = c.checksummed := by
  unfold GptCopy.checksummed closedCopy
  dsimp only
  rw [closed_little 4 12 (by omega)]
  unfold closed
  rw [bytes_inside (by omega), bytes_inside (by omega)]

theorem closed_valid {disk : Disk} {lba : Nat} {c : GptCopy}
    (whole : c.header.size = disk.blockSize) : (closedCopy c).Valid disk lba ↔ c.Valid disk lba := by
  by_cases large : 92 ≤ c.header.size
  · have l : ∀ p k, p + k ≤ 92 → (closedCopy c).header.little p k = c.header.little p k :=
      fun p k h => closed_little k p (by omega)
    have es : (closedCopy c).entries.slice 0 (closedCopy c).entries.size =
        c.entries.slice 0 c.entries.size := bytes_inside (Nat.le_of_eq (Nat.zero_add _))
    constructor
    · intro v
      have h := v.headerSize
      rw [l 12 4 (by omega)] at h
      have cs := closed_checksummed (c := c) h.1 (by omega)
      refine ⟨by rw [← l 0 8 (by omega)]; exact v.signature, ⟨h.1, h.2.1, whole⟩, ?_, ?_, ?_, ?_,
        ?_⟩
      · rw [← cs, ← l 16 4 (by omega)]; exact v.headerChecksum
      · rw [← l 24 8 (by omega)]; exact v.position
      · rw [← l 84 4 (by omega)]; exact v.entrySize
      · rw [← l 80 4 (by omega), ← l 84 4 (by omega)]; exact v.entriesSize
      · rw [← es, ← l 88 4 (by omega)]; exact v.entriesChecksum
    · intro v
      have h := v.headerSize
      have cs := closed_checksummed (c := c) h.1 (by omega)
      refine ⟨by rw [l 0 8 (by omega)]; exact v.signature, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [l 12 4 (by omega)]; exact ⟨h.1, h.2.1, whole⟩
      · rw [cs, l 16 4 (by omega)]; exact v.headerChecksum
      · rw [l 24 8 (by omega)]; exact v.position
      · rw [l 84 4 (by omega)]; exact v.entrySize
      · rw [l 80 4 (by omega), l 84 4 (by omega)]; exact v.entriesSize
      · rw [es, l 88 4 (by omega)]; exact v.entriesChecksum
  · constructor <;> intro v <;> have h := v.headerSize <;> omega

theorem filterMap_same {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem closed_partitions {disk : Disk} {lba : Nat} {c : GptCopy} (v : c.Valid disk lba) :
    (closedCopy c).partitions = c.partitions := by
  have h := v.headerSize
  have e80 : (closedCopy c).header.little 80 4 = c.header.little 80 4 :=
    closed_little 4 80 (by omega)
  have e84 : (closedCopy c).header.little 84 4 = c.header.little 84 4 :=
    closed_little 4 84 (by omega)
  have es := v.entriesSize
  have each := v.entrySize
  unfold GptCopy.partitions
  rw [e80]
  refine filterMap_same fun i hi => ?_
  have hi := List.mem_range.mp hi
  dsimp only
  rw [e84]
  have : (i + 1) * c.header.little 84 4 ≤ c.entries.size := by
    rw [es]; exact Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at this
  have l : ∀ k n, k + n ≤ 128 → (closedCopy c).entries.little (i * c.header.little 84 4 + k) n =
      c.entries.little (i * c.header.little 84 4 + k) n :=
    fun k n h => closed_little n _ (by omega)
  have l0 := l 0 16 (by omega)
  rw [Nat.add_zero] at l0
  rw [l0, l 32 8 (by omega), l 40 8 (by omega)]

theorem closed_mbr {b : Bytes} (h : (closed b).little 510 2 = 0xaa55) : 512 ≤ b.size := by
  refine Classical.byContradiction fun x => ?_
  have z : (closed b).byte 511 = 0 := ite_eq_right (by omega)
  have := ((closed b).byte 510).toNat_lt
  simp only [Bytes.little, Nat.reduceAdd, z] at h
  have : (0 : UInt8).toNat = 0 := rfl
  omega

theorem closed_mbrPartitions {b : Bytes} (h : 512 ≤ b.size) :
    LeanBoot.Partition.mbrPartitions (closed b) = LeanBoot.Partition.mbrPartitions b := by
  unfold LeanBoot.Partition.mbrPartitions
  refine filterMap_same fun i hi => ?_
  have hi := List.mem_range.mp hi
  dsimp only
  rw [closed_byte (by omega), closed_little 4 _ (by omega), closed_little 4 _ (by omega)]

/-- What an accepted table is, whichever it is. -/
theorem reading_from {r : Room} {disk : Disk} {reads : Reads} {table : Table}
    (h : reading r disk reads = some table) :
    table.partitions = reads.listed table.source ∧
    table.partitions.Pairwise Span.Apart ∧
    (∀ p ∈ table.partitions, 0 < p.length ∧ p.start + p.length ≤ disk.blocks) ∧
    match table.source with
    | .primary => reads.primary.Valid disk 1 ∧ ∀ p ∈ table.partitions,
        reads.primary.header.little 40 8 ≤ p.start ∧
          p.start + p.length ≤ reads.primary.header.little 48 8 + 1
    | .backup => reads.backup.Valid disk (disk.blocks - 1) ∧ ¬ reads.primary.Valid disk 1 ∧
        ∀ p ∈ table.partitions, reads.backup.header.little 40 8 ≤ p.start ∧
          p.start + p.length ≤ reads.backup.header.little 48 8 + 1
    | .mbr => reads.mbr.little 510 2 = 0xaa55 ∧ ∀ i < 4, reads.mbr.byte (450 + 16 * i) ≠ 0xee := by
  unfold reading at h
  by_cases f : Fits disk reads
  case neg => unfold found at h; rw [ite_eq_right f] at h; cases h
  rw [found_eq r disk reads f] at h
  -- What holds of either copy of a GPT.
  have gpt : ∀ {lba c l}, c.header.size = disk.blockSize →
      Spec.Partition.copy (room r.words) disk lba (closedCopy c) = .ok l →
      c.Valid disk lba ∧ Spec.Partition.spans l = c.partitions ∧
        (Spec.Partition.spans l).Pairwise Span.Apart ∧
        (∀ p ∈ Spec.Partition.spans l, 0 < p.length ∧ p.start + p.length ≤ disk.blocks) ∧
        ∀ p ∈ Spec.Partition.spans l, c.header.little 40 8 ≤ p.start ∧
          p.start + p.length ≤ c.header.little 48 8 + 1 := by
    intro lba c l whole e
    obtain ⟨v, s, a, i⟩ := Spec.Partition.copy_ok (c := closedCopy c) whole e
    have v' := (closed_valid whole).mp v
    have large := v'.headerSize
    rw [closed_partitions v'] at s
    have e40 : (closedCopy c).header.little 40 8 = c.header.little 40 8 :=
      closed_little 8 40 (by omega)
    have e48 : (closedCopy c).header.little 48 8 = c.header.little 48 8 :=
      closed_little 8 48 (by omega)
    rw [e40, e48] at i
    exact ⟨v', s, a, fun p hp => ⟨(i p hp).1, (i p hp).2.1⟩, fun p hp => (i p hp).2.2⟩
  unfold Spec.Partition.table at h
  dsimp only at h
  split at h
  · next l e =>
    cases h
    obtain ⟨v, s, a, i, u⟩ := gpt f.primary e
    exact ⟨s, a, i, v, u⟩
  · cases h
  · next e =>
    have bad : ¬ reads.primary.Valid disk 1 := fun v =>
      Spec.Partition.copy_invalid e ((closed_valid f.primary).mpr v)
    split at h
    · next l e =>
      cases h
      obtain ⟨m1, m2, s, a, i⟩ := Spec.Partition.mbr_ok e
      have large := closed_mbr m1
      rw [closed_mbrPartitions large] at s
      refine ⟨s, a, i, by rw [← closed_little 2 510 (by omega)]; exact m1, fun i hi => ?_⟩
      rw [← closed_byte (b := reads.mbr) (by omega)]
      exact m2 i hi
    · cases h
    · split at h
      · next l e =>
        cases h
        obtain ⟨v, s, a, i, u⟩ := gpt f.backup e
        exact ⟨s, a, i, v, bad, u⟩
      · cases h

/-- What the firmware makes of a disk keeps every promise. -/
theorem reading_kept (r : Room) : LeanBoot.Partition.Promise (reading r) where
  listed_right _ _ _ h := (reading_from h).1
  inside_disk _ _ _ h := (reading_from h).2.2.1
  partitions_apart _ _ _ h := (reading_from h).2.1
  inside_usable _ _ _ h copy which := by
    have x := (reading_from h).2.2.2
    rcases which with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rw [e] at x
    · exact x.2
    · exact x.2.2
  primary_checked _ _ _ h e := by
    have x := (reading_from h).2.2.2
    rw [e] at x; exact x.1
  backup_checked _ _ _ h e := by
    have x := (reading_from h).2.2.2
    rw [e] at x; exact ⟨x.1, x.2.1⟩
  mbr_checked _ _ _ h e := by
    have x := (reading_from h).2.2.2
    rw [e] at x; exact x

/-- What the words held before does not matter. -/
theorem reading_same (r : Room) (earlier : Nat → UInt64) :
    reading { r with earlier } = reading r := by
  funext disk reads
  unfold reading
  by_cases f : Fits disk reads
  · rw [found_eq _ _ _ f, found_eq _ _ _ f]
  · unfold found; rw [ite_eq_right f, ite_eq_right f]

/-- How many entries the firmware keeps room for. -/
def rooms : Nat := 1024

/-- The words that the firmware uses. By `reading_same` it does not matter what they hold. -/
def Room.firmware : Room := ⟨UInt64.ofNat (32 + 4 * rooms), by decide, fun _ => 0⟩

end LeanBoot.Core.Partition

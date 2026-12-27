-- SPDX-License-Identifier: MIT
import LeanBoot.Crc32.Theorems
import LeanBoot.Partition.Refinement

/-!
# Partition tables: one entry after the other
-/

namespace LeanBoot.Core.Partition

open LeanBoot.Spec.Partition (Entry fit list)
open Rows

variable {n w : UInt64}

/-! ## All of them -/

theorem list_length {read : List Entry → Nat → Option Entry} :
    ∀ {count l}, list read count = some l → l.length = count := by
  intro count
  induction count with
  | zero => intro l h; cases h; rfl
  | succ k ih =>
    intro l h
    unfold list at h
    cases e : list read k with
    | none => rw [e] at h; cases h
    | some before =>
      rw [e] at h
      simp only [bind, Option.bind] at h
      cases e' : read before k with
      | none => rw [e'] at h; cases h
      | some new => rw [e'] at h; cases h; simp [ih e]

end LeanBoot.Core.Partition

/-!
# Partition tables: what the specification accepts

The entries of an accepted table are those the table states, each in a place of its own. A table
that is invalid fails the checks that UEFI asks for.
-/

namespace LeanBoot.Spec.Partition

open LeanBoot.Core.Partition (fit_top gptEntry_top mbrEntry_top little_split)
open LeanBoot.Core (little_lt)
open LeanBoot.Partition (Disk GptCopy crc32 mbrPartitions)

/-- The blocks of an entry that is in use. -/
def Entry.used (e : Entry) : Option Span := if e.span.length = 0 then none else some e.span

/-- The partitions among some entries. -/
def spans (l : List Entry) : List Span := l.filterMap Entry.used

theorem spans_mem {l : List Entry} {p : Span} (h : p ∈ spans l) :
    ∃ e ∈ l, e.span = p ∧ 0 < p.length := by
  obtain ⟨e, he, u⟩ := List.mem_filterMap.mp h
  unfold Entry.used at u
  split at u
  · cases u
  · cases u; exact ⟨e, he, rfl, by omega⟩

/-- How the steps of reading a list go together. -/
theorem list_induction {read : List Entry → Nat → Option Entry} {P : Nat → List Entry → Prop}
    (zero : P 0 []) (succ : ∀ k before e, P k before → read before k = some e →
      P (k + 1) (before ++ [e])) : ∀ {count l}, list read count = some l → P count l := by
  intro count
  induction count with
  | zero => intro l h; cases h; exact zero
  | succ k ih =>
    intro l h
    unfold list at h
    cases e : list read k with
    | none => rw [e] at h; cases h
    | some before =>
      rw [e] at h
      simp only [bind, Option.bind] at h
      cases e' : read before k with
      | none => rw [e'] at h; cases h
      | some new => rw [e'] at h; cases h; exact succ _ _ _ (ih e) e'

/-- A new entry is apart from those before it. -/
def Fitting (read : List Entry → Nat → Option Entry) : Prop :=
  ∀ before i e, read before i = some e → e.span.length = 0 ∨
    ∀ e' ∈ before, e'.span.length = 0 ∨ Span.Apart e'.span e.span

theorem fit_apart {low high start stop : Nat} {before : List Entry} {signature : Nat × Nat}
    {e : Entry} (h : fit low high before start stop signature = some e) :
    ∀ e' ∈ before, e'.span.length = 0 ∨ Span.Apart e'.span e.span := by
  unfold fit at h
  split at h
  · next c =>
    cases h
    intro e' he'
    have := c.2.2.2 e' he'
    simp only [Span.Apart]
    omega
  · cases h

theorem list_apart {read : List Entry → Nat → Option Entry} (f : Fitting read) {count : Nat}
    {l : List Entry} (h : list read count = some l) : (spans l).Pairwise Span.Apart := by
  refine list_induction (P := fun _ l => (spans l).Pairwise Span.Apart) .nil
    (fun k before e ih new => ?_) h
  unfold spans at ih ⊢
  rw [List.filterMap_append]
  refine List.pairwise_append.mpr ⟨ih, ?_, fun a ha b hb => ?_⟩
  · simp only [List.filterMap_cons, List.filterMap_nil]
    cases e.used <;> simp
  · obtain ⟨ea, hea, rfl, la⟩ := spans_mem ha
    obtain ⟨eb, heb, rfl, lb⟩ := spans_mem (l := [e]) hb
    rw [List.mem_singleton.mp heb] at lb ⊢
    rcases f _ _ _ new with z | z
    · omega
    · exact (z ea hea).resolve_left (by omega)

/-- What a list holds, from what each entry is. -/
theorem list_spans {read : List Entry → Nat → Option Entry} {f : Nat → Option Span}
    (each : ∀ before i e, read before i = some e → e.used = f i) {count : Nat} {l : List Entry}
    (h : list read count = some l) : spans l = (List.range count).filterMap f := by
  refine list_induction (P := fun k l => spans l = (List.range k).filterMap f) rfl
    (fun k before e ih new => ?_) h
  unfold spans at ih ⊢
  rw [List.range_succ, List.filterMap_append, List.filterMap_append, ih]
  simp only [List.filterMap_cons, List.filterMap_nil, each _ _ _ new]

theorem fit_used {low high start stop : Nat} {before : List Entry} {signature : Nat × Nat}
    {e : Entry} (h : fit low high before start stop signature = some e) :
    e.used = some ⟨start, stop - start⟩ ∧ low ≤ start := by
  unfold fit at h
  split at h
  · next c =>
    cases h
    exact ⟨ite_eq_right (by dsimp only; omega), c.1⟩
  · cases h

theorem little16 (b : Bytes) (p : Nat) :
    b.little p 16 = b.little p 8 + b.little (p + 8) 8 * 18446744073709551616 := by
  simp only [Bytes.little, Nat.add_assoc, Nat.reduceAdd]; omega

-- Otherwise Lean may try to compute it.
attribute [local irreducible] Bytes.little

theorem gptEntry_used {h : Header} {entries : Bytes} {before : List Entry} {i : Nat} {e : Entry}
    (x : gptEntry h entries before i = some e) :
    e.used = (if entries.little (i * h.each) 16 = 0 then none
      else some ⟨entries.little (i * h.each + 32) 8,
        entries.little (i * h.each + 40) 8 + 1 - entries.little (i * h.each + 32) 8⟩) ∧
      (e.span.length = 0 ∨ h.low ≤ e.span.start) := by
  unfold gptEntry at x
  dsimp only at x
  rw [little16]
  split at x
  · next z => cases x; exact ⟨(ite_eq_left (by omega)).symm, .inl rfl⟩
  · next z =>
    refine ⟨(fit_used x).1.trans (ite_eq_right (by omega)).symm, .inr ?_⟩
    have := (fit_used x).2
    unfold fit at x
    split at x
    · cases x; exact this
    · cases x

theorem gptEntry_fitting (h : Header) (entries : Bytes) : Fitting (gptEntry h entries) := by
  intro before i e x
  unfold gptEntry at x
  dsimp only at x
  split at x
  · cases x; exact .inl rfl
  · exact .inr (fit_apart x)

theorem mbrEntry_used {blocks : Nat} {block : Bytes} {before : List Entry} {i : Nat} {e : Entry}
    (x : mbrEntry blocks block before i = some e) :
    e.used = if block.byte (446 + 16 * i + 4) = 0 ∨ block.little (446 + 16 * i + 12) 4 = 0
      then none else some ⟨block.little (446 + 16 * i + 8) 4,
        block.little (446 + 16 * i + 12) 4⟩ := by
  unfold mbrEntry at x
  rw [show 446 + 16 * i + 4 = 450 + 16 * i by omega, show 446 + 16 * i + 12 = 458 + 16 * i by omega,
    show 446 + 16 * i + 8 = 454 + 16 * i by omega]
  split at x
  · next u =>
    simp only [mbrUsed, decide_eq_true_eq, Ne] at u
    have := (fit_used x).1
    rw [this, ite_eq_right (by rintro (a | a) <;> simp_all), Nat.add_sub_cancel_left]
  · next u =>
    simp only [mbrUsed, decide_eq_true_eq, Ne] at u
    cases x
    refine (ite_eq_left ?_).symm
    by_cases a : block.byte (450 + 16 * i) = 0
    · exact .inl a
    · exact .inr (Classical.byContradiction fun b => u ⟨a, b⟩)

theorem mbrEntry_fitting (blocks : Nat) (block : Bytes) : Fitting (mbrEntry blocks block) := by
  intro before i e x
  unfold mbrEntry at x
  split at x
  · exact .inr (fit_apart x)
  · cases x; exact .inl rfl

/-! ## One copy of a GPT -/

theorem copy_ok {room : Nat} {disk : Disk} {lba : Nat} {c : GptCopy} {l : List Entry}
    (whole : c.header.size = disk.blockSize) (h : copy room disk lba c = .ok l) :
    c.Valid disk lba ∧ spans l = c.partitions ∧ (spans l).Pairwise Span.Apart ∧
      ∀ p ∈ spans l, 0 < p.length ∧ p.start + p.length ≤ disk.blocks ∧
        c.header.little 40 8 ≤ p.start ∧ p.start + p.length ≤ c.header.little 48 8 + 1 := by
  unfold copy header at h
  split at h
  · cases h
  next c1 =>
  split at h
  · cases h
  next c2 =>
  simp only [bind, Except.bind] at h
  unfold gpt at h
  dsimp only at h
  split at h
  · cases h
  next c3 =>
  split at h
  case h_2 => cases h
  next l' hl =>
  cases h
  simp only [not_or, Decidable.not_not, Nat.not_lt] at c1 c3
  obtain ⟨hs, sum, pos, each⟩ := c1
  have hs' : c.header.little 0 8 = 0x5452415020494645 ∧ 92 ≤ c.header.little 12 4 ∧
      c.header.little 12 4 ≤ c.header.size := Classical.byContradiction fun x =>
    hs (ite_eq_right x)
  refine ⟨⟨hs'.1, ⟨hs'.2.1, whole ▸ hs'.2.2, whole⟩, sum, pos, each, c3.1, c3.2⟩, ?_,
    list_apart (gptEntry_fitting _ _) hl, fun p hp => ?_⟩
  · exact list_spans (f := fun i => if c.entries.little (i * c.header.little 84 4) 16 = 0 then none
      else some ⟨c.entries.little (i * c.header.little 84 4 + 32) 8,
        c.entries.little (i * c.header.little 84 4 + 40) 8 + 1 -
          c.entries.little (i * c.header.little 84 4 + 32) 8⟩)
      (fun _ _ _ x => (gptEntry_used x).1) hl
  · obtain ⟨e, he, rfl, pos⟩ := spans_mem hp
    have top := Core.Partition.list_all (fun _ _ _ x => gptEntry_top x) hl e he
    have low := Core.Partition.list_all (fun _ _ _ x => (gptEntry_used x).2) hl e he
    dsimp only at top low
    omega

theorem copy_invalid {room : Nat} {disk : Disk} {lba : Nat} {c : GptCopy}
    (h : copy room disk lba c = .error .invalid) : ¬ c.Valid disk lba := by
  intro v
  unfold copy header at h
  have hs : headerSize c.header = some (c.header.little 12 4) :=
    ite_eq_left ⟨v.signature, v.headerSize.1, v.headerSize.2.2 ▸ v.headerSize.2.1⟩
  have e := v.entrySize
  rw [ite_eq_right (by
    rw [hs]
    simp only [reduceCtorEq, false_or, not_or, Decidable.not_not, Nat.not_lt]
    exact ⟨v.headerChecksum, v.position, e⟩)] at h
  split at h
  · cases h
  · simp only [bind, Except.bind] at h
    unfold gpt at h
    dsimp only at h
    rw [ite_eq_right (by
      simp only [not_or, Decidable.not_not]
      exact ⟨v.entriesSize, v.entriesChecksum⟩)] at h
    split at h <;> cases h

theorem mbr_ok {room blocks : Nat} {block : Bytes} {l : List Entry}
    (h : mbr room blocks block = .ok l) :
    block.little 510 2 = 0xaa55 ∧ (∀ i < 4, block.byte (450 + 16 * i) ≠ 0xee) ∧
      spans l = mbrPartitions block ∧ (spans l).Pairwise Span.Apart ∧
      ∀ p ∈ spans l, 0 < p.length ∧ p.start + p.length ≤ blocks := by
  unfold mbr at h
  split at h
  case isFalse => cases h
  next c =>
  split at h
  · cases h
  split at h
  case h_2 => cases h
  next l' hl =>
  cases h
  refine ⟨c.1, c.2.1, list_spans (fun _ _ _ x => mbrEntry_used x) hl,
    list_apart (mbrEntry_fitting _ _) hl, fun p hp => ?_⟩
  obtain ⟨e, he, rfl, pos⟩ := spans_mem hp
  exact ⟨pos, Core.Partition.list_all (fun _ _ _ x => mbrEntry_top x) hl e he⟩

end LeanBoot.Spec.Partition

/-!
# Partition tables: the core keeps its promises

`reading` is what the firmware does with the linked calls and with the checksums of
`LeanBoot.Crc32.Impl` to find the partitions of a disk.
-/

namespace LeanBoot.Core.Partition

open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Partition (Disk GptCopy Reads Source Table)
open LeanBoot.Spec.Partition (Entry Header Refusal)
open Rows

-- Otherwise Lean may try to compute them, where it only has to see that two of them are the same.
attribute [local irreducible] headerSize header gpt mbr Spec.Partition.header Spec.Partition.gpt
  Spec.Partition.mbr Spec.Partition.headerSize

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

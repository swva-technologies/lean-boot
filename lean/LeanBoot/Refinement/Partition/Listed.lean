-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Partition
import LeanBoot.Refinement.Partition.Calls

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

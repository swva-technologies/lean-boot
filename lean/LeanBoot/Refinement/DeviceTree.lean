-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.DeviceTree.Walk
import LeanBoot.Refinement.DeviceTree.Safe

/-!
# Device tree reader: the core meets its specification

`read_did` joins the parts: whatever the bytes and the words held, the words end up
showing the specification's answer. `answer` reads them back as one, and `sized` and
`reader` state the two linked calls as the cores `LeanBoot.Promises.Spec` speaks of.
-/

-- A chain of stores is simplified by one list of rules, not all of use in each place.
set_option linter.unusedSimpArgs false

namespace LeanBoot.Core.DeviceTree

open LeanBoot.Spec.DeviceTree
open Mem (word put)

variable {n w : UInt64} {t : Input n} {m : Mem w}

/-! ## The size -/

theorem size_eq (first : UInt64) : (size first).toNat =
    if first.toNat / 4294967296 = 0xd00dfeed ∧ 40 ≤ first.toNat % 4294967296 ∧
      first.toNat % 4294967296 ≤ 2097152 then first.toNat % 4294967296 else 0 := by
  unfold size
  simp only [← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.toNat_div, UInt64.toNat_mod,
    UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  split <;> simp

theorem split_big (b : Bytes) :
    b.big 0 8 / 4294967296 = b.big 0 4 ∧ b.big 0 8 % 4294967296 = b.big 4 4 := by
  have := big8 b 0
  have := big4_lt b 0
  have := big4_lt b (0 + 4)
  simp only [Nat.zero_add] at *
  omega

/-! ## The whole reader -/

/-- The most rounds the reader's loops make together, for a tree of any size. -/
def mostRounds : Nat := 8650752

theorem read_did : Shows (DeviceTree.read n w t m) (Spec.DeviceTree.read t.view (roomIn w)) ∧
    (DeviceTree.read n w t m).rounds ≤ m.rounds + mostRounds := by
  have hw : Holds (put (put m 0 1) 1 0) [] := ⟨by simp, by simp, fun i h => by simp at h⟩
  show Shows (readTree t m) _ ∧ (readTree t m).rounds ≤ _
  unfold readTree Spec.DeviceTree.read
  dsimp only
  have refused : ∀ {a : Answer}, a = .error .malformed →
      Shows (put (put m 0 1) 1 0) a ∧ (put (put m 0 1) 1 0).rounds ≤ m.rounds + mostRounds := by
    rintro a rfl; exact ⟨by simp [Shows], by simp [mostRounds]⟩
  have small : (40 ≤ n) = (40 ≤ n.toNat) := by rw [UInt64.le_iff_toNat_le]; rfl
  by_cases c : 40 ≤ n.toNat
  case neg =>
    rw [ite_eq_right (by rw [small]; exact fun x => c x.1)]
    have x : t.view.size < 40 := by show n.toNat < 40; omega
    exact refused (by unfold header?; rw [ite_eq_left x])
  have hT := (size_eq (double t 0))
  rw [double_eq 0 (by simp; omega)] at hT
  simp only [UInt64.toNat_zero, (split_big t.view).1, (split_big t.view).2] at hT
  have h8 := cell_eq t 8 (by simp; omega)
  have h12 := cell_eq t 12 (by simp; omega)
  have h16 := cell_eq t 16 (by simp; omega)
  have h20 := cell_eq t 20 (by simp; omega)
  have h24 := cell_eq t 24 (by simp; omega)
  have h32 := cell_eq t 32 (by simp; omega)
  have h36 := cell_eq t 36 (by simp; omega)
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h8 h12 h16 h20 h24 h32 h36
  have b8 := big4_lt t.view 8
  have b12 := big4_lt t.view 12
  have b16 := big4_lt t.view 16
  have b32 := big4_lt t.view 32
  have b36 := big4_lt t.view 36
  generalize size (double t 0) = total at *
  have a1 : (t.cell 8 + t.cell 36).toNat = t.view.big 8 4 + t.view.big 36 4 := by
    rw [UInt64.toNat_add, h8, h36]; omega
  have a2 : (t.cell 12 + t.cell 32).toNat = t.view.big 12 4 + t.view.big 32 4 := by
    rw [UInt64.toNat_add, h12, h32]; omega
  simp only [ne_eq, ← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.toNat_mod, a1, a2, h8, h16,
    h20, h24, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, UInt64.toNat_zero]
  have vs : t.view.size = n.toNat := rfl
  unfold header? size?
  have nb : ¬ t.view.size < 40 := by omega
  rw [ite_eq_right nb]
  by_cases s : t.view.big 0 4 = 0xd00dfeed ∧ 40 ≤ t.view.big 4 4 ∧ t.view.big 4 4 ≤ 2097152
  case neg =>
    rw [ite_eq_right s] at hT
    rw [ite_eq_right (by omega)]
    exact refused (by simp [s])
  rw [ite_eq_left s] at hT
  rw [show (2 : Nat) ^ 21 = 2097152 by decide, ite_eq_left s]
  simp only [Span.Inside, vs]
  by_cases d : t.view.big 4 4 ≤ n.toNat ∧ 17 ≤ t.view.big 20 4 ∧ t.view.big 24 4 ≤ 17 ∧
      t.view.big 16 4 % 8 = 0 ∧ t.view.big 8 4 % 4 = 0 ∧ 40 ≤ t.view.big 8 4 ∧
      t.view.big 8 4 + t.view.big 36 4 ≤ t.view.big 4 4 ∧
      t.view.big 12 4 + t.view.big 32 4 ≤ t.view.big 4 4
  case neg =>
    rw [ite_eq_right (by rw [hT]; exact fun x => d ⟨x.2.2.1, x.2.2.2⟩), ite_eq_right d]
    exact refused rfl
  rw [ite_eq_left (by rw [hT]; exact ⟨c, by omega, d⟩), ite_eq_left d]
  dsimp only
  have hf : Fits n ⟨t.view.big 16 4, t.view.big 4 4, ⟨t.view.big 8 4, t.view.big 36 4⟩,
      ⟨t.view.big 12 4, t.view.big 32 4⟩⟩ :=
    ⟨d.1, s.2.2, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2⟩
  have hm : Holds (finding (put (put (put (put m 0 1) 1 0) 4 0) 5 0) 2 0 0 0) [] := by
    unfold finding
    exact (((((hw.put _ _ _ (by simp)).put _ _ _ (by simp)).put _ _ _ (by simp)).put _ _ _
      (by simp)).put _ _ _ (by simp)).put _ _ _ (by simp)
  have r := reservations_did (t := t) hm (by simp [finding])
    (by constructor <;> simp [finding, code]) total (t.cell 16) (by omega) (by omega) (by omega)
  rw [hT, h16] at r
  have hr : (finding (put (put (put (put m 0 1) 1 0) 4 0) 5 0) 2 0 0 0).rounds = m.rounds := by
    simp [finding]
  generalize finding (put (put (put (put m 0 1) 1 0) 4 0) 5 0) 2 0 0 0 = m0 at *
  have sh := r.shows_
  have rr := r.rounds
  generalize DeviceTree.reservations t total (t.cell 16) m0 = m1 at *
  generalize Spec.DeviceTree.reservations _ _ _ _ _ _ = ans at *
  simp only [Mem.word_eq, UInt64.toNat_zero, ← UInt64.toNat_inj]
  by_cases z : m1.read 0 = 0
  case neg =>
    obtain ⟨e, rfl⟩ := sh.nonzero z
    rw [ite_eq_right (by simpa [← UInt64.toNat_inj] using z)]
    exact ⟨sh, by unfold mostRounds; omega⟩
  obtain ⟨found, rfl, hh⟩ := sh.zero z
  rw [ite_eq_left (by rw [z]; rfl)]
  have wk := walk_did (t := t) (m := put (put (put m1 0 1) 2 0) 3 0) (found := found) hf
    (strings := t.cell 12) (size := t.cell 32) (stop := t.cell 8 + t.cell 36) (p := t.cell 8)
    h12 h32 a1 h8 ⟨by simp, ((hh.put _ _ _ (by simp)).put _ _ _ (by simp)).put _ _ _ (by simp),
      by simp, by simp, by simp, trivial, by simp [h8], by rw [h8]; exact Nat.le_refl _⟩
  rw [h8] at wk
  refine ⟨wk.1, ?_⟩
  have := wk.2
  simp only [Mem.rounds_put] at this
  unfold mostRounds; omega

/-! ## The words as an answer -/

/-- The kind a number stands for. -/
def kindOf : Nat → Kind
  | 1 => .memory
  | 2 => .reserved
  | 3 => .unmapped
  | 4 => .pool
  | 5 => .distributor
  | 6 => .cpuInterface
  | 7 => .timer
  | 8 => .psci
  | 9 => .virtio
  | 10 => .uart
  | 11 => .clock
  | _ => .window

/-- Finding `i` in the words. -/
noncomputable def findingAt (m : Mem w) (i : Nat) : Finding :=
  let at_ (k : Nat) := (m.read (32 + 8 * i + k)).toNat
  { kind := kindOf (at_ 0), name := ⟨at_ 1, at_ 2⟩, range := ⟨at_ 3, at_ 4⟩, interrupt := at_ 5,
    flag := at_ 6 = 1, link := at_ 7 }

/-- The answer the words show: what a caller of the linked code reads in them. -/
noncomputable def answer (m : Mem w) : Answer :=
  if m.read 0 = 0 then .ok ((List.range (m.read 1).toNat).map (findingAt m))
  else if m.read 0 = 1 then .error .malformed
  else .error .full

theorem answer_eq {a : Answer} (s : Shows m a) : answer m = a := by
  unfold answer
  match a with
  | .error .malformed => simp only [Shows] at s; simp [s]
  | .error .full => simp only [Shows] at s; simp [s]
  | .ok found =>
    obtain ⟨z, hh⟩ := s
    rw [ite_eq_left z]
    congr 1
    apply List.ext_getElem (by simp [hh.count])
    intro i h1 h2
    have e := hh.each i h2
    rw [List.getElem_map, List.getElem_range]
    generalize found[i] = f at e
    have e0 := e 0 (by omega)
    have e1 := e 1 (by omega)
    have e2 := e 2 (by omega)
    have e3 := e 3 (by omega)
    have e4 := e 4 (by omega)
    have e5 := e 5 (by omega)
    have e6 := e 6 (by omega)
    have e7 := e 7 (by omega)
    obtain ⟨kind, ⟨a, b⟩, ⟨c, d⟩, i, flag, l⟩ := f
    simp only [field] at e0 e1 e2 e3 e4 e5 e6 e7
    simp only [findingAt, e0, e1, e2, e3, e4, e5, e6, e7, Finding.mk.injEq, and_true, true_and]
    constructor
    · cases kind <;> rfl
    · cases flag <;> simp

/-! ## The two calls as cores -/

/-- The bytes `n`, as the memory a caller hands over. -/
def input (n : UInt64) (byte : Nat → UInt8) : Input n :=
  ⟨Array.ofFn fun i : Fin n.toNat => byte i, by simp⟩

/-- Bytes that end where the memory does. -/
def bytes (n : Nat) (byte : Nat → UInt8) : Bytes := ⟨n, fun i => if i < n then byte i else 0⟩

theorem input_view (n : UInt64) (byte : Nat → UInt8) :
    (input n byte).view = bytes n.toNat byte := by
  unfold Input.view input bytes
  congr 1
  funext i
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> rfl

/-- How much memory a caller hands over. -/
structure Sizes where
  /-- The bytes that may hold a tree. -/
  tree : UInt64
  /-- The words for the answer. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat

/-- The words as the caller left them: anything at all. -/
def Sizes.mem (s : Sizes) (earlier : Nat → UInt64) : Mem s.words :=
  ⟨Array.ofFn fun i : Fin s.words.toNat => earlier i, by simp, s.enough, 0⟩

/-- The linked call `lean_boot_tree_read` beside its specification. Its input is what the
bytes hold and what the words held before. -/
noncomputable def reader : LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64)) Answer where
  specification s i := Spec.DeviceTree.read (bytes s.tree.toNat i.1) ((s.words.toNat - 32) / 8)
  running s i := answer (DeviceTree.read s.tree s.words (input s.tree i.1) (s.mem i.2))
  rounds s i := (DeviceTree.read s.tree s.words (input s.tree i.1) (s.mem i.2)).rounds
  budget _ := mostRounds

/-- The linked call `lean_boot_tree_size` beside its specification: the size of the tree
that starts with these bytes, or 0. It has no loop. -/
def sized : LeanBoot.Core Unit (Nat → UInt8) Nat where
  specification _ byte := (size? ⟨8, byte⟩).getD 0
  running _ byte := (size (UInt64.ofNat ((⟨8, byte⟩ : Bytes).big 0 8))).toNat
  rounds _ _ := 0
  budget _ := 0

theorem reader_kept : reader.Promise where
  equal s i := by
    have := answer_eq (read_did (t := input s.tree i.1) (m := s.mem i.2)).1
    rw [input_view] at this
    exact this
  bounded s i := by
    have := (read_did (t := input s.tree i.1) (m := s.mem i.2)).2
    simpa [reader, Sizes.mem] using this

theorem sized_kept : sized.Promise where
  equal _ byte := by
    have hb := split_big ⟨8, byte⟩
    have h0 := big4_lt ⟨8, byte⟩ 0
    have h4 := big4_lt ⟨8, byte⟩ 4
    simp only [sized, size_eq, size?, UInt64.toNat_ofNat', Nat.reducePow]
    rw [Nat.mod_eq_of_lt (by omega), hb.1, hb.2]
    split <;> rfl
  bounded _ _ := Nat.le_refl _

/-! ## What the promises for device trees ask -/

/-- What a caller asks with: the words it hands over, and what they held. -/
structure Question where
  /-- How many words. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat
  /-- What they held. -/
  earlier : Nat → UInt64

/-- What the firmware takes from the findings: the names of nodes, and ranges of
addresses. A finding of the reservation block has no name. No property's value leaves the
reader as a range of the tree: it is decoded inside. -/
def found (findings : List Finding) : LeanBoot.DeviceTree.Found where
  strings := (findings.map (·.name)).filter (· ≠ ⟨0, 0⟩)
  values := []
  addresses := findings.map (·.range)

/-- The running reader on a tree. No caller can hold 2^64 bytes, so there is no answer
for them. -/
noncomputable def find (q : Question) (tree : Bytes) : Option LeanBoot.DeviceTree.Found :=
  if tree.size < 2 ^ 64 then
    match reader.running ⟨UInt64.ofNat tree.size, q.words, q.enough⟩ (tree.byte, q.earlier) with
    | .ok findings => some (found findings)
    | .error _ => none
  else none

/-- What the reader found, in the terms of its specification. -/
theorem find_safe {q : Question} {tree : Bytes} {f : LeanBoot.DeviceTree.Found}
    (e : find q tree = some f) : ∃ findings, f = found findings ∧
      LeanBoot.DeviceTree.statedSize tree ≤ tree.size ∧
      LeanBoot.DeviceTree.statedSize tree ≤ 2 ^ 21 ∧
      ∀ g ∈ findings, Safe tree (LeanBoot.DeviceTree.statedSize tree) g := by
  unfold find at e
  split at e
  case isFalse => cases e
  next hs =>
    rw [reader_kept.equal] at e
    split at e
    case h_2 => cases e
    next findings er =>
      cases e
      have en : (UInt64.ofNat tree.size).toNat = tree.size := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hs]
      simp only [reader, en] at er
      obtain ⟨h0, h1, h2, h3⟩ := read_safe er
      have es : LeanBoot.DeviceTree.statedSize (bytes tree.size tree.byte) =
          LeanBoot.DeviceTree.statedSize tree := by
        have h0 : 40 ≤ tree.size := h0
        simp only [LeanBoot.DeviceTree.statedSize, Bytes.big, bytes]
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      rw [es] at h1 h2 h3
      refine ⟨findings, rfl, h1, h2, fun g hg => ?_⟩
      have h1 : LeanBoot.DeviceTree.statedSize tree ≤ tree.size := h1
      obtain ⟨hn, hr⟩ := h3 g hg
      refine ⟨hn.imp id fun x => ⟨x.start, x.inside, ?_, fun p hp => ?_⟩, hr⟩
      · have := x.zero
        have := x.inside
        simp only [bytes] at *
        rw [ite_eq_left (by omega)] at *; assumption
      · have h := x.none_before p hp
        have := x.inside
        have := hp.2
        simp only [bytes] at h
        rwa [ite_eq_left (by omega)] at h

theorem find_kept : LeanBoot.DeviceTree.Promise find where
  strings_inside q tree f e s hs := by
    obtain ⟨findings, rfl, h1, -, h⟩ := find_safe e
    simp only [found, List.mem_filter, List.mem_map, decide_eq_true_eq] at hs
    obtain ⟨⟨g, hg, rfl⟩, ne⟩ := hs
    have x := (h g hg).name.resolve_left ne
    exact ⟨x.inside, h1, x.zero, x.none_before⟩
  values_inside q tree f e v hv := by
    obtain ⟨findings, rfl, -⟩ := find_safe e
    cases hv
  addresses_do_not_wrap q tree f e a ha := by
    obtain ⟨findings, rfl, -, -, h⟩ := find_safe e
    simp only [found, List.mem_map] at ha
    obtain ⟨g, hg, rfl⟩ := ha
    exact (h g hg).range
  large_refused q tree hl := by
    cases e : find q tree with
    | none => rfl
    | some f => obtain ⟨-, -, -, h, -⟩ := find_safe e; omega

end LeanBoot.Core.DeviceTree

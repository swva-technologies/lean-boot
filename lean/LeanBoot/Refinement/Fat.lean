-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Fat.Calls

/-!
# FAT volumes: the core keeps its promises

`reading`, `directory` and `root` are what the firmware reads with the linked calls. It asks what
to read next, reads that, and asks again, until the core says that this was all. The proof is
about any volume whose first sector the core accepted, whatever its allocation table holds.
-/

namespace LeanBoot.Core.Fat

open LeanBoot.Core.DeviceTree (bytes)
open LeanBoot.Fat (Volume File Read)
open LeanBoot.Spec.Fat (Geometry Walk Run Next Sound Going Done Right window)

/-- The words a caller hands over, and what they hold before the first call. -/
structure Room where
  /-- How many words. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat
  /-- What they held. -/
  earlier : Nat → UInt64
  /-- The calls that were made before, for other files. -/
  before : List Call

/-- The words of the firmware, for the first file that it reads. -/
def Room.firmware : Room := ⟨32, by decide, fun _ => 0, []⟩

/-- What is handed over with the first sector. -/
def Room.sizes (r : Room) (v : Volume) : Sizes := ⟨UInt64.ofNat v.sectorSize, r.words, r.enough⟩

/-- The first sector. -/
def Room.boot (r : Room) (v : Volume) : Boot := ⟨v.byte, UInt64.ofNat v.sectors, r.earlier⟩

open Classical in
/-- Where everything is, by the running code, if this is what the first sector of the volume
says. -/
noncomputable def shown (r : Room) (v : Volume) : Option Geometry :=
  if v.sectors < 2 ^ 64 ∧ v.sectorSize < 2 ^ 64 then
    match opener.running (r.sizes v) (r.boot v) with
    | some g => if v = g.volume v.sectors v.byte then some g else none
    | none => none
  else none

/-- The call that goes on with a part of the table that was read. -/
def held (v : Volume) (number first count : Nat) : Call :=
  .follow (UInt64.ofNat number) (UInt64.ofNat (count * v.sectorSize))
    fun i => v.byte (first * v.sectorSize + i)

/-- The call before any part was read. No entry is in the last window there could be. -/
def bare : Call := .follow 0xffffffffffffffff 0 fun _ => 0

/-- How often the firmware asks what to read, at most. There is an answer for each cluster and
one for each part of the table. -/
def asks : Nat := 2 ^ 25

/-- Asks what to read and reads it, until everything is read. The firmware keeps parts of the
table that it read before, and does not read them again. -/
noncomputable def drive (r : Room) (v : Volume) : (most : Nat) → List Call → Call → Read →
    Option (Walk × Read)
  | 0, _, _, _ => none
  | most + 1, calls, call, sofar =>
    match follower.running (r.sizes v) (r.boot v, calls, call) with
    | .run x _ => drive r v most (calls ++ [call]) call (Spec.Fat.add v sofar x)
    | .table number first count _ =>
      drive r v most (calls ++ [call]) (held v number first count) (Spec.Fat.look sofar first count)
    | .finished k => some (k, sofar)
    | .refused => none

/-- Nothing was read. -/
def nothing : Read := ⟨[], [], 0⟩

/-- Goes on in a file from a place in its chain that was reached before: `cluster`, after `index`
others. The place that this read reaches is told beside what was read. -/
noncomputable def resuming (r : Room) (v : Volume) (f : File) (index cluster offset length : Nat) :
    Option (Walk × Read) :=
  if (shown r v).isSome ∧ f.first < 2 ^ 32 ∧ f.size < 2 ^ 32 ∧ index < 2 ^ 32 ∧ cluster < 2 ^ 32 ∧
      offset < 2 ^ 64 ∧ length < 2 ^ 64 then
    drive r v asks (r.before ++ [.file (UInt64.ofNat f.first) (UInt64.ofNat f.size)
      (UInt64.ofNat index) (UInt64.ofNat cluster) (UInt64.ofNat offset) (UInt64.ofNat length)])
      bare nothing
  else none

/-- Reads a part of a file from the start of its chain. -/
noncomputable def reading (r : Room) (v : Volume) (f : File) (offset length : Nat) : Option Read :=
  (resuming r v f 0 f.first offset length).map fun a => { a.2 with links := a.1.index }

/-- Reads a directory. The last link is the one that leads to the end mark. -/
noncomputable def directory (r : Room) (v : Volume) (first : Nat) : Option Read :=
  if (shown r v).isSome ∧ first < 2 ^ 32 then
    (drive r v asks (r.before ++ [.directory (UInt64.ofNat first)]) bare nothing).map fun a =>
      { a.2 with links := a.1.index + 1 }
  else none

/-- Reads the fixed root directory, in one piece. -/
noncomputable def root (r : Room) (v : Volume) : Option Read :=
  match shown r v with
  | some g => if g.rootSectors = 0 then none else
      some (Spec.Fat.add v nothing ⟨g.rootStart, g.rootSectors, 0, g.rootSectors * g.sector⟩)
  | none => none

/-! ## Why that is right -/

theorem ofNat_toNat {x : Nat} (h : x < 2 ^ 64) : (UInt64.ofNat x).toNat = x := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem shown_did {r : Room} {v : Volume} {g : Geometry} (h : shown r v = some g) :
    (r.boot v).answer (r.sizes v) = some g ∧ Sound v.sectors g ∧
      v = g.volume v.sectors v.byte := by
  unfold shown at h
  by_cases c : v.sectors < 2 ^ 64 ∧ v.sectorSize < 2 ^ 64
  case neg => rw [ite_eq_right c] at h; cases h
  rw [ite_eq_left c, opener_kept.equal] at h
  show Boot.answer _ _ = _ ∧ _
  dsimp only at h
  cases e : (r.boot v).answer (r.sizes v) with
  | none => rw [e] at h; cases h
  | some g' =>
    rw [e] at h
    dsimp only at h
    split at h
    case isFalse => cases h
    next same =>
      cases h
      refine ⟨rfl, ?_, same⟩
      have s := (Spec.Fat.opened_sound e).1
      unfold Room.boot at s
      dsimp only at s
      rwa [ofNat_toNat c.1] at s

/-- A call that goes on with a part of the table as it is on the disk, or with none. -/
def Holds (g : Geometry) (byte : Nat → UInt8) (c : Call) : Prop :=
  ∃ number size table, c = .follow number size table ∧
    (bytes size.toNat table = g.part byte number.toNat ∨
      ∀ x < g.clusters + 2, g.at_ x / window ≠ number.toNat)

theorem holds_bare {blocks : Nat} {g : Geometry} (s : Sound blocks g) (byte : Nat → UInt8) :
    Holds g byte bare := by
  refine ⟨_, _, _, rfl, .inr fun x hx e => ?_⟩
  have := s.clusters
  have : x * g.bits ≤ 0xffffff7 * 32 :=
    Nat.mul_le_mul (by omega) (by rcases s.bits with b | b | b <;> omega)
  have a : g.at_ x ≤ x * g.bits := Nat.div_le_self _ _
  have b : g.at_ x / window ≤ g.at_ x := Nat.div_le_self _ _
  have c : (0xffffffffffffffff : UInt64).toNat = 18446744073709551615 := rfl
  omega

theorem holds_held {blocks : Nat} {g : Geometry} (s : Sound blocks g) (byte : Nat → UInt8)
    {number : Nat} (h : number < 2 ^ 32) :
    Holds g byte (held (g.volume blocks byte) number (g.windowFirst number)
      (g.windowCount number)) := by
  obtain ⟨-, -, -, -, one⟩ := sound_sizes s
  have small : g.windowCount number * g.sector ≤ window := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) ?_
    exact Nat.le_of_eq one
  have w : window = 8192 := rfl
  refine ⟨_, _, _, rfl, .inl ?_⟩
  show bytes (UInt64.ofNat (g.windowCount number * g.sector)).toNat _ = _
  rw [ofNat_toNat (by omega), ofNat_toNat (by omega)]
  rfl

theorem follow_finished {g : Geometry} {number most : Nat} {table : Bytes} {k : Walk}
    (h : k.finished = true) : g.follow number table (most + 1) k = .finished k := by
  rw [Geometry.follow]; exact ite_eq_left h

theorem plays_push (g : Geometry) (calls : List Call) (c : Call) :
    plays g (calls ++ [c]) = c.next g (plays g calls) := by
  unfold plays; rw [List.foldl_append]; rfl

/-- One call that goes on, by the specification. -/
theorem told_follow {r : Room} {v : Volume} {g : Geometry} (h : shown r v = some g)
    {calls : List Call} {k : Walk} (hk : (plays g calls).walk = some k) (number size : UInt64)
    (table : Nat → UInt8) :
    let c := Call.follow number size table
    let next := g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k
    follower.running (r.sizes v) (r.boot v, calls, c) = next ∧
    ((plays g (calls ++ [c])).walk = match next with
      | .run _ go => some go
      | .table _ _ _ go => some go
      | .finished at_ => some at_
      | .refused => none) := by
  dsimp only
  rw [(told_did _ _ _ _).1, plays_push]
  unfold tells
  rw [(shown_did h).1]
  unfold Call.next
  dsimp only
  rw [hk]
  dsimp only
  cases g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k <;> exact ⟨rfl, rfl⟩

theorem links_succ : Spec.Fat.links = 8388607 + 1 := rfl

/-- Whatever `drive` reads is right, from any walk on. -/
theorem drive_did {r : Room} {blocks : Nat} {g : Geometry} {byte : Nat → UInt8}
    (h : shown r (g.volume blocks byte) = some g) {start offset : Nat} :
    ∀ {most : Nat} {calls : List Call} {c : Call} {k : Walk} {l : List Nat} {sofar : Read}
      {k' : Walk} {done : Read},
      (plays g calls).walk = some k → Holds g byte c →
      (k.finished = false ∧ Going g (g.volume blocks byte) start offset k l sofar ∨
        k.finished = true ∧ Done g (g.volume blocks byte) start offset k.to k l sofar) →
      drive r (g.volume blocks byte) most calls c sofar = some (k', done) →
      ∃ l', k'.directory = k.directory ∧ k'.finished = true ∧
        Done g (g.volume blocks byte) start offset k.to k' l' done := by
  have s : Sound blocks g := (shown_did h).2.1
  intro most
  induction most with
  | zero => intro _ _ _ _ _ _ _ _ _ _ e; exact absurd e nofun
  | succ most ih =>
    intro calls c k l sofar k' done hk hc hs e
    obtain ⟨number, size, table, rfl, ht⟩ := hc
    obtain ⟨t1, t2⟩ := told_follow h hk number size table
    rw [drive, t1] at e
    rcases hs with ⟨hf, go⟩ | ⟨hf, over⟩
    · have n := Spec.Fat.follow_right s ht (most := Spec.Fat.links) hf go
      generalize g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k = next at t2 e n
      cases next with
      | run x k2 =>
        dsimp only at t2 e
        obtain ⟨n1, n2, l2, n3⟩ := n
        obtain ⟨l3, a, b, d⟩ := ih t2 ⟨_, _, _, rfl, ht⟩ (n2 ▸ n3) e
        exact ⟨l3, a.trans n1, b, n2 ▸ d⟩
      | table n first count k2 =>
        dsimp only at t2 e
        obtain ⟨rfl, rfl, n1, n2, n3, n4, n5, l2, n6⟩ := n
        have n7 : Going g (g.volume blocks byte) start offset k2 l2
            (Spec.Fat.look sofar (g.windowFirst n) (g.windowCount n)) :=
          { n6 with length := n6.length, right := n6.right.look n2 }
        obtain ⟨l3, a, b, d⟩ := ih t2 (holds_held s byte n1) (.inl ⟨n5, n7⟩) e
        exact ⟨l3, a.trans n3, b, n4 ▸ d⟩
      | finished _ => exact n.elim
      | refused => cases e
    · rw [links_succ, follow_finished hf] at e
      cases e
      exact ⟨l, rfl, hf, over⟩

theorem shown_volume {r : Room} {v : Volume} (h : (shown r v).isSome = true) :
    ∃ g blocks byte, v = g.volume blocks byte ∧ shown r v = some g ∧ Sound blocks g := by
  obtain ⟨g, e⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨-, b, c⟩ := shown_did e
  exact ⟨g, _, _, c, e, b⟩

theorem right_nothing {v : Volume} (offset : Nat) : Right v offset [] nothing :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => nomatch h⟩

/-- Going on from a place that was reached before is right too. The first case is that nothing
was asked for. Otherwise the place that is told was reached as well, so the next read may go on
from there. -/
theorem resuming_did {r : Room} {v : Volume} {f : File} {index cluster offset length : Nat}
    {l : List Nat} (hp : Spec.Fat.Path v f.first l cluster) (hl : l.length = index) {k : Walk}
    {done : Read} (h : resuming r v f index cluster offset length = some (k, done)) :
    (min (offset + length) f.size ≤ offset ∧ k.index = 0 ∧ k.cluster = f.first ∧ done = nothing) ∨
    ∃ l', Spec.Fat.Path v f.first l' k.cluster ∧ l'.length = k.index ∧ v.IsData k.cluster ∧
      Right v offset (l' ++ [k.cluster]) done ∧
      offset + done.bytes.length = min (offset + length) f.size ∧
      k.index * v.clusterSize ≤ min (offset + length) f.size := by
  unfold resuming at h
  split at h
  case isFalse => cases h
  next c =>
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := c
  obtain ⟨g, blocks, byte, rfl, e, s⟩ := shown_volume c0
  have hk : (plays g (r.before ++ [.file (UInt64.ofNat f.first) (UInt64.ofNat f.size)
      (UInt64.ofNat index) (UInt64.ofNat cluster) (UInt64.ofNat offset)
      (UInt64.ofNat length)])).walk = some (g.file f.first f.size index cluster offset length) := by
    rw [plays_push]
    show some (g.file _ _ _ _ _ _) = _
    rw [ofNat_toNat (by omega), ofNat_toNat (by omega), ofNat_toNat (by omega),
      ofNat_toNat (by omega), ofNat_toNat c5, ofNat_toNat c6]
  generalize r.before ++ [_] = calls at hk h
  unfold Geometry.file at hk
  dsimp only at hk
  rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2, Nat.mod_eq_of_lt c4] at hk
  have cpos : 0 < g.cluster := Nat.mul_pos s.each.1 (by have := sector_le s.sector; omega)
  have fin : ∀ {k0 : Walk} {l0 : List Nat}, k0.directory = false → k0.finished = false →
      k0.to = min (offset + length) f.size → (plays g calls).walk = some k0 →
      Going g (g.volume blocks byte) f.first offset k0 l0 nothing →
      ∃ l', Spec.Fat.Path (g.volume blocks byte) f.first l' k.cluster ∧ l'.length = k.index ∧
        (g.volume blocks byte).IsData k.cluster ∧
        Right (g.volume blocks byte) offset (l' ++ [k.cluster]) done ∧
        offset + done.bytes.length = min (offset + length) f.size ∧
        k.index * (g.volume blocks byte).clusterSize ≤ min (offset + length) f.size := by
    intro k0 l0 h1 h2 h3 h4 h5
    obtain ⟨l', a, b, d⟩ := drive_did e h4 (holds_bare s byte) (.inl ⟨h2, h5⟩) h
    have x := d.file (a.trans h1)
    rw [h3] at x
    exact ⟨l', d.path, d.index, d.data, d.right, x.1, x.2⟩
  by_cases a : min (offset + length) f.size ≤ offset
  · rw [ite_eq_left a] at hk
    obtain ⟨number, size, table, hb, ht⟩ := holds_bare s byte
    obtain ⟨t1, -⟩ := told_follow e hk number size table
    rw [hb, asks, show 2 ^ 25 = 33554431 + 1 from rfl, drive, t1, links_succ, follow_finished rfl] at h
    cases h
    exact .inl ⟨a, rfl, rfl, rfl⟩
  rw [ite_eq_right a] at hk
  by_cases b : index ≤ offset / g.cluster
  · rw [ite_eq_left b] at hk
    refine .inr (fin rfl rfl rfl hk ⟨hp, hl, ⟨Nat.le_refl _, by simp⟩, fun j hj => ?_,
      .inr ⟨rfl, b⟩, rfl, ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => nomatch h⟩,
      fun _ => ⟨Nat.not_le.mp a, ?_⟩, nofun⟩)
    · dsimp only at hj; omega
    · exact Nat.lt_of_le_of_lt ((Nat.le_div_iff_mul_le cpos).mp b) (Nat.not_le.mp a)
  · rw [ite_eq_right b] at hk
    refine .inr (fin (l0 := []) rfl rfl rfl hk ⟨.none, rfl, ⟨Nat.le_refl _, by simp⟩,
      fun j hj => ?_, .inr ⟨rfl, Nat.zero_le _⟩, rfl, right_nothing _,
      fun _ => ⟨Nat.not_le.mp a, ?_⟩, nofun⟩)
    · dsimp only at hj; omega
    · dsimp only; omega

/-- Reading files is safe, whatever the volume holds. -/
theorem reading_kept (r : Room) : LeanBoot.Fat.FilePromise (reading r) := by
  have all : ∀ {v f offset length done}, reading r v f offset length = some done →
      ∃ (k : Walk) (x : Read), done = { x with links := k.index } ∧
        ((min (offset + length) f.size ≤ offset ∧ k.index = 0 ∧ k.cluster = f.first ∧ x = nothing) ∨
        ∃ l', Spec.Fat.Path v f.first l' k.cluster ∧ l'.length = k.index ∧ v.IsData k.cluster ∧
          Right v offset (l' ++ [k.cluster]) x ∧
          offset + x.bytes.length = min (offset + length) f.size ∧
          k.index * v.clusterSize ≤ min (offset + length) f.size) := by
    intro v f offset length done h
    obtain ⟨⟨k, x⟩, a, b⟩ := Option.map_eq_some_iff.mp h
    exact ⟨k, x, b.symm, resuming_did .none rfl a⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v f offset length done hc h
    obtain ⟨k, x, rfl, ⟨-, a, -, -⟩ | ⟨l, -, -, -, -, -, a⟩⟩ := all h
    · exact a ▸ Nat.zero_le _
    · exact Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hc).mpr a)
  · intro v f offset length done h
    obtain ⟨k, x, rfl, ⟨-, -, -, rfl⟩ | ⟨l, -, -, -, a, -, -⟩⟩ := all h
    · exact fun _ h => nomatch h
    · exact a.sectors
  · intro v f offset length done h
    obtain ⟨k, x, rfl, ⟨a, -, -, rfl⟩ | ⟨l, -, -, -, -, a, -⟩⟩ := all h
    · show 0 = _; omega
    · dsimp only; omega
  · intro v f offset length done hc h some_
    obtain ⟨k, x, rfl, ⟨-, -, -, rfl⟩ | ⟨l, a, b, c, d, -, -⟩⟩ := all h
    · exact absurd rfl some_
    · exact ⟨_, a.chain c, by simp [b], d.bytes⟩

theorem directory_did {r : Room} {v : Volume} {first : Nat} {done : Read}
    (h : directory r v first = some done) : ∃ (k : Walk) (l : List Nat) (x : Read),
      done = { x with links := k.index + 1 } ∧ Spec.Fat.Path v first l k.cluster ∧
      l.length = k.index ∧ v.IsData k.cluster ∧ Right v 0 (l ++ [k.cluster]) x ∧
      v.isEnd (v.table k.cluster) = true ∧ x.bytes.length = (k.index + 1) * v.clusterSize ∧
      (k.index + 1) * v.clusterSize ≤ 2 ^ 21 := by
  unfold directory at h
  split at h
  case isFalse => cases h
  next c =>
  obtain ⟨c0, c1⟩ := c
  obtain ⟨g, blocks, byte, rfl, e, s⟩ := shown_volume c0
  obtain ⟨⟨k, x⟩, a, b⟩ := Option.map_eq_some_iff.mp h
  have hk : (plays g (r.before ++ [.directory (UInt64.ofNat first)])).walk =
      some ⟨true, first, 0, first, 0, 0, false⟩ := by
    rw [plays_push]
    show some (Spec.Fat.directory _) = _
    rw [ofNat_toNat (by omega)]
    unfold Spec.Fat.directory
    rw [Nat.mod_eq_of_lt c1]
  obtain ⟨l, d1, d2, d⟩ := drive_did (l := []) (start := first) (offset := 0) e hk
    (holds_bare s byte) (.inl ⟨rfl, ⟨.none, rfl, ⟨Nat.le_refl _, by simp⟩,
      fun j hj => by dsimp only at hj; omega, .inr ⟨rfl, Nat.zero_le _⟩, rfl, right_nothing _,
      nofun, fun _ => by simp⟩⟩) a
  obtain ⟨t1, t2, t3⟩ := d.tree d1
  rw [Nat.zero_add] at t2
  exact ⟨k, l, x, b.symm, d.path, d.index, d.data, d.right, t1, t2, t3⟩

theorem root_did {r : Room} {v : Volume} {done : Read} (h : root r v = some done) :
    ∃ g blocks byte, v = g.volume blocks byte ∧ Sound blocks g ∧ 0 < g.rootSectors ∧
      done = Spec.Fat.add v nothing ⟨g.rootStart, g.rootSectors, 0, g.rootSectors * g.sector⟩ := by
  unfold root at h
  cases e : shown r v with
  | none => rw [e] at h; cases h
  | some g =>
    rw [e] at h
    dsimp only at h
    split at h
    case isTrue => cases h
    next n =>
      cases h
      obtain ⟨-, s, c⟩ := shown_did e
      exact ⟨g, _, _, c, s, Nat.pos_of_ne_zero n, rfl⟩

/-- Reading directories is safe, whatever the volume holds. -/
theorem directory_kept (r : Room) : LeanBoot.Fat.DirectoryPromise (directory r) (root r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v first done hc h
    obtain ⟨k, l, x, rfl, -, -, -, -, -, -, a⟩ := directory_did h
    exact Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hc).mpr a)
  · intro v first done h
    rcases h with h | h
    · obtain ⟨k, l, x, rfl, -, -, -, -, -, a, b⟩ := directory_did h
      exact Nat.le_trans (Nat.le_of_eq a) b
    · obtain ⟨g, blocks, byte, rfl, s, -, rfl⟩ := root_did h
      simpa [Spec.Fat.add, nothing, Spec.Fat.directoryMost] using s.rootMost
  · intro v first done h
    rcases h with h | h
    · obtain ⟨k, l, x, rfl, -, -, -, a, -⟩ := directory_did h
      exact a.sectors
    · obtain ⟨g, blocks, byte, rfl, s, -, rfl⟩ := root_did h
      intro n hn
      have h1 := s.root
      have h2 := s.data
      simp only [Spec.Fat.add, nothing, List.nil_append, List.mem_map, List.mem_range] at hn
      obtain ⟨i, hi, rfl⟩ := hn
      show _ < blocks
      omega
  · intro v first done hc h
    obtain ⟨k, l, x, rfl, a, b, c, d, e, f, -⟩ := directory_did h
    refine ⟨_, a.chain c, ⟨k.cluster, by simp, e⟩, by simp [b], by simp [b, f], fun i hi => ?_⟩
    have := d.bytes i hi
    rwa [Nat.zero_add] at this
  · intro v done h
    obtain ⟨g, blocks, byte, rfl, s, pos, rfl⟩ := root_did h
    have l := sector_le s.sector
    refine ⟨Nat.mul_pos pos (by omega), by simp [Spec.Fat.add, nothing]; rfl, rfl,
      fun i hi => ⟨?_, fun _ => ?_⟩⟩
    · simp only [Spec.Fat.add, nothing, List.nil_append, List.length_map, List.length_range] at hi ⊢
      rw [List.getElem?_map, List.getElem?_range hi]
      rfl
    · simp only [Spec.Fat.add, nothing, List.nil_append, List.length_map, List.length_range,
        List.mem_map, List.mem_range] at hi ⊢
      refine ⟨i / g.sector, (Nat.div_lt_iff_lt_mul (by omega)).mpr hi, ?_⟩
      show _ = (g.rootStart * g.sector + i) / g.sector
      rw [Nat.add_comm (_ * _), Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]

end LeanBoot.Core.Fat

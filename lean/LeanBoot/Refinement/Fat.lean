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

/-- Reads a part of a file. -/
noncomputable def reading (r : Room) (v : Volume) (f : File) (offset length : Nat) : Option Read :=
  if (shown r v).isSome ∧ f.first < 2 ^ 32 ∧ f.size < 2 ^ 32 ∧ offset < 2 ^ 64 ∧ length < 2 ^ 64 then
    (drive r v asks [.file (UInt64.ofNat f.first) (UInt64.ofNat f.size) 0 (UInt64.ofNat f.first)
      (UInt64.ofNat offset) (UInt64.ofNat length)] bare nothing).map fun a =>
        { a.2 with links := a.1.index }
  else none

/-- Reads a directory. The last link is the one that leads to the end mark. -/
noncomputable def directory (r : Room) (v : Volume) (first : Nat) : Option Read :=
  if (shown r v).isSome ∧ first < 2 ^ 32 then
    (drive r v asks [.directory (UInt64.ofNat first)] bare nothing).map fun a =>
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
    follower.running (r.sizes v) (r.boot v, calls, .follow number size table) =
      g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k ∧
    ∀ go, (g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k = .refused ∨
      (plays g (calls ++ [.follow number size table])).walk = some go) →
      g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k = .refused ∨
      (∃ x, g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k = .run x go) ∨
      (∃ n f c, g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k = .table n f c go) ∨
      g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k = .finished go := by
  rw [follower_kept.equal, plays_push]
  show tells _ _ _ _ = _ ∧ _
  unfold tells
  rw [(shown_did h).1]
  unfold Call.next
  dsimp only
  rw [hk]
  dsimp only
  cases e : g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k with
  | run x go => exact ⟨rfl, fun g' h => by rcases h with h | h <;> cases h; exact .inr (.inl ⟨_, rfl⟩)⟩
  | table n f c go =>
    exact ⟨rfl, fun g' h => by rcases h with h | h <;> cases h; exact .inr (.inr (.inl ⟨_, _, _, rfl⟩))⟩
  | finished go => exact ⟨rfl, fun g' h => by rcases h with h | h <;> cases h; exact .inr (.inr (.inr rfl))⟩
  | refused => exact ⟨rfl, fun _ _ => .inl rfl⟩

end LeanBoot.Core.Fat

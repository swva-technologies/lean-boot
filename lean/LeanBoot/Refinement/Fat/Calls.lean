-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Fat.Chains
import LeanBoot.Refinement.Fat.Followed
import LeanBoot.DeviceTree.Refinement.Linked

/-!
# FAT volumes: the linked calls

`opener` is the linked call that reads the first sector, and `follower` the ones that read files
and directories after it, each beside its specification.
-/

namespace LeanBoot.Core.Fat

variable {w : UInt64}

open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Fat (Volume File Read)
open LeanBoot.Spec.Fat (Geometry Walk Run Next Sound)

/-! ## The first sector -/

/-- What `lean_boot_fat_open` is asked. -/
structure Boot where
  /-- The first sector. -/
  sector : Nat → UInt8
  /-- How many sectors there are. -/
  blocks : UInt64
  /-- What the words held before. -/
  earlier : Nat → UInt64

/-- What the core must answer to it. -/
def Boot.answer (s : Sizes) (b : Boot) : Option Geometry :=
  Spec.Fat.opened b.blocks.toNat (bytes s.bytes.toNat b.sector)

/-- The words after that. -/
def begun (s : Sizes) (b : Boot) : Mem s.words :=
  openCall s.bytes s.words b.blocks (input s.bytes b.sector) (s.mem b.earlier)

theorem begun_did (s : Sizes) (b : Boot) :
    accepted (begun s b) = b.answer s ∧ spent (begun s b) = 0 := by
  have h := open_did (input s.bytes b.sector) b.blocks (s.mem b.earlier)
  have e : begun s b = openVolume (input s.bytes b.sector) b.blocks (s.mem b.earlier) := by
    unfold begun openCall; rw [after_eq]
  rw [input_view, ← e, spent_eq (begun s b)] at h
  unfold Boot.answer
  exact ⟨h.1, h.2⟩

/-- The linked call `lean_boot_fat_open` beside its specification. -/
noncomputable abbrev opener : LeanBoot.Core Sizes Boot (Option Geometry) where
  specification s b := b.answer s
  running s b := accepted (begun s b)
  rounds s b := spent (begun s b)
  budget _ := 0

theorem opener_kept : opener.Promise where
  equal s b := (begun_did s b).1
  bounded s b := Nat.le_of_eq (begun_did s b).2

/-! ## Files and directories -/

/-- A call after the volume was opened. -/
inductive Call where
  /-- Starts to read a file, by `lean_boot_fat_file`. -/
  | file (first size index cluster offset length : UInt64)
  /-- Starts to read a directory, by `lean_boot_fat_directory`. -/
  | directory (first : UInt64)
  /-- Goes on, by `lean_boot_fat_follow`, with this window of the table in memory. -/
  | follow (number size : UInt64) (table : Nat → UInt8)

/-- Where a reader is: what it was answered last, and the walk it is on. There is none before a
start and after a refusal. -/
structure Place where
  /-- The last answer. -/
  answer : Next
  /-- The walk. -/
  walk : Option Walk

/-- One call, by the specification. -/
def Call.next (g : Geometry) (p : Place) : Call → Place
  | .file first size index cluster offset length => ⟨.refused, some (g.file first.toNat size.toNat
      index.toNat cluster.toNat offset.toNat length.toNat)⟩
  | .directory first => ⟨.refused, some (Spec.Fat.directory first.toNat)⟩
  | .follow number size table => match p.walk with
    | none => ⟨.refused, none⟩
    | some k => match g.follow number.toNat (bytes size.toNat table) Spec.Fat.links k with
      | .run r go => ⟨.run r go, some go⟩
      | .table n f c go => ⟨.table n f c go, some go⟩
      | .finished at_ => ⟨.finished at_, some at_⟩
      | .refused => ⟨.refused, none⟩

/-- The words, and whether the caller may go on: it does not after a refusal. -/
structure State (w : UInt64) where
  /-- The words. -/
  mem : Mem w
  /-- Whether there is a walk. -/
  live : Bool
  /-- The last answer. -/
  answer : Next

open Classical in
/-- One call, by the running code. -/
noncomputable def Call.made {w : UInt64} (s : State w) : Call → State w
  | .file first size index cluster offset length =>
    ⟨fileCall w first size index cluster offset length s.mem, true, .refused⟩
  | .directory first => ⟨directoryCall w first s.mem, true, .refused⟩
  | .follow number size table =>
    if s.live then
      let m := followCall size w number (input size table) s.mem
      ⟨m, answer m ≠ .refused, answer m⟩
    else ⟨s.mem, false, .refused⟩

/-- What holds between the words and the specification. -/
structure Tells {w : UInt64} (blocks : Nat) (g : Geometry) (s : State w) (p : Place) : Prop where
  /-- The volume was accepted. -/
  sound : Sound blocks g
  /-- The words still say where everything is. -/
  geometry : geometry s.mem = g
  /-- The answers are the same. -/
  answer : s.answer = p.answer
  /-- And so is the walk. -/
  walk : p.walk = if s.live then some (walk s.mem) else none
  /-- Its numbers do not wrap round. -/
  steady : s.live = true → (Fat.walk s.mem).finished = false → Fat.Steady g (Fat.walk s.mem)

theorem mask_eq (x : UInt64) : (x &&& 0xffffffff).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  show x.toNat &&& (2 ^ 32 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem start_did (m : Mem w) (d cluster index from_ to finished : UInt64) :
    walk (start m d cluster index from_ to finished) =
      ⟨d = 1, cluster.toNat, index.toNat, cluster.toNat, from_.toNat, to.toNat, finished = 1⟩ ∧
    Same m (start m d cluster index from_ to finished) :=
  ⟨by simp [start, walk, move], by simp [start, geometry, move], by simp [start, move]⟩

theorem file_did {blocks : Nat} (m : Mem w) (s : Sound blocks (geometry m))
    (first size index cluster offset length : UInt64) :
    walk (file m first size index cluster offset length) = (geometry m).file first.toNat
      size.toNat index.toNat cluster.toNat offset.toNat length.toNat ∧
    Same m (file m first size index cluster offset length) ∧
    ((walk (file m first size index cluster offset length)).finished = false →
      Fat.Steady (geometry m) (walk (file m first size index cluster offset length))) := by
  obtain ⟨-, -, l3, l4, -⟩ := sound_sizes s
  have ef := mask_eq first
  have ec := mask_eq cluster
  have es := mask_eq size
  have bf : first.toNat % 2 ^ 32 < 4294967296 := Nat.mod_lt _ (by decide)
  have bc : cluster.toNat % 2 ^ 32 < 4294967296 := Nat.mod_lt _ (by decide)
  have bs : size.toNat % 2 ^ 32 < 4294967296 := Nat.mod_lt _ (by decide)
  have cs : (m.word 3 * m.word 2).toNat = (geometry m).cluster := by
    rw [UInt64.toNat_mul, Mem.word_eq, Mem.word_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt l4 (by decide))
  generalize hm : file m first size index cluster offset length = m'
  unfold file at hm
  unfold Geometry.file
  dsimp only at hm ⊢
  generalize first &&& 0xffffffff = f at ef hm
  generalize cluster &&& 0xffffffff = c at ec hm
  generalize size &&& 0xffffffff = z at es hm
  rw [← ef, ← ec, ← es]
  rw [← ef] at bf
  rw [← ec] at bc
  rw [← es] at bs
  have c1 : (z ≤ offset ∨ length = 0) ↔
      min (offset.toNat + length.toNat) z.toNat ≤ offset.toNat := by
    rw [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_zero]; omega
  by_cases a : z ≤ offset ∨ length = 0
  · rw [ite_eq_left a] at hm
    subst hm
    rw [ite_eq_left (c1.mp a)]
    obtain ⟨e, same⟩ := start_did m 0 f 0 0 0 1
    refine ⟨e, same, fun x => ?_⟩
    rw [e] at x; cases x
  · rw [ite_eq_right a] at hm
    rw [ite_eq_right (mt c1.mpr a)]
    have a' := mt c1.mpr a
    rw [not_or, UInt64.le_iff_toNat_le] at a
    have hz : (z - offset).toNat = z.toNat - offset.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have et : (if z - offset ≤ length then z else offset + length).toNat =
        min (offset.toNat + length.toNat) z.toNat := by
      rw [ite_toNat UInt64.le_iff_toNat_le, hz, UInt64.toNat_add]
      split
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    generalize (if z - offset ≤ length then z else offset + length) = to at et hm
    rw [← et] at a' ⊢
    have ht : to.toNat < 4294967296 := by omega
    have c2 : index ≤ offset / (m.word 3 * m.word 2) ↔
        index.toNat ≤ offset.toNat / (geometry m).cluster := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, cs]
    by_cases b : index ≤ offset / (m.word 3 * m.word 2)
    · rw [ite_eq_left b] at hm
      subst hm
      rw [ite_eq_left (c2.mp b)]
      obtain ⟨e, same⟩ := start_did m 0 c index offset to 0
      refine ⟨e, same, fun _ => ?_⟩
      rw [e]
      have mul : index.toNat * (geometry m).cluster ≤ offset.toNat :=
        (Nat.le_div_iff_mul_le (by omega)).mp (c2.mp b)
      exact ⟨bc, bc, .inl rfl, by dsimp only; omega, fun _ => ⟨Nat.not_le.mp a', ht⟩, nofun⟩
    · rw [ite_eq_right b] at hm
      subst hm
      rw [ite_eq_right (mt c2.mpr b)]
      obtain ⟨e, same⟩ := start_did m 0 f 0 offset to 0
      refine ⟨e, same, fun _ => ?_⟩
      rw [e]
      exact ⟨bf, bf, .inl rfl, by simp, fun _ => ⟨Nat.not_le.mp a', ht⟩, nofun⟩

theorem answer_cases (m : Mem w) : answer m = .refused ∨ (∃ r, answer m = .run r (walk m)) ∨
    (∃ n f c, answer m = .table n f c (walk m)) ∨ answer m = .finished (walk m) := by
  unfold answer
  by_cases a : m.read 0 = 0
  · rw [ite_eq_left a]; exact .inr (.inl ⟨_, rfl⟩)
  rw [ite_eq_right a]
  by_cases b : m.read 0 = 1
  · rw [ite_eq_left b]; exact .inr (.inr (.inl ⟨_, _, _, rfl⟩))
  rw [ite_eq_right b]
  by_cases c : m.read 0 = 2
  · rw [ite_eq_left c]; exact .inr (.inr (.inr rfl))
  · rw [ite_eq_right c]; exact .inl rfl

/-- The walk that an answer goes on with is the one in the words. -/
theorem answer_walk {m : Mem w} {p : Place} (h : p = match answer m with
      | .run r go => ⟨.run r go, some go⟩
      | .table n f c go => ⟨.table n f c go, some go⟩
      | .finished at_ => ⟨.finished at_, some at_⟩
      | .refused => ⟨.refused, none⟩) :
    p.answer = answer m ∧ p.walk = if answer m = .refused then none else some (walk m) := by
  rcases answer_cases m with e | ⟨_, e⟩ | ⟨_, _, _, e⟩ | e <;> rw [e] at h ⊢ <;> subst h <;> simp

theorem made_did {blocks : Nat} {g : Geometry} {s : State w} {p : Place} (h : Tells blocks g s p)
    (c : Call) : Tells blocks g (c.made s) (c.next g p) ∧
      spent (c.made s).mem ≤ spent s.mem + Spec.Fat.links := by
  obtain ⟨sound, geo, ans, wlk, steady⟩ := h
  subst geo
  cases c with
  | file first size index cluster offset length =>
    obtain ⟨e, same, st⟩ := file_did s.mem sound first size index cluster offset length
    exact ⟨⟨sound, same.geometry, rfl, (congrArg some e).symm, fun _ => st⟩,
      Nat.le_trans (Nat.le_of_eq same.rounds) (Nat.le_add_right _ _)⟩
  | directory first =>
    obtain ⟨e, same⟩ := start_did s.mem 1 (first &&& 0xffffffff) 0 0 0 0
    rw [mask_eq] at e
    refine ⟨⟨sound, same.geometry, rfl, (congrArg some e).symm, fun _ _ => ?_⟩,
      Nat.le_trans (Nat.le_of_eq same.rounds) (Nat.le_add_right _ _)⟩
    show Fat.Steady _ (walk (start s.mem 1 (first &&& 0xffffffff) 0 0 0 0))
    rw [e]
    have b : first.toNat % 2 ^ 32 < 4294967296 := Nat.mod_lt _ (by decide)
    exact ⟨b, b, .inl rfl, by simp, nofun, fun _ => Nat.zero_le _⟩
  | follow number size table =>
    unfold Call.made Call.next
    dsimp only
    rw [wlk]
    by_cases l : s.live = true
    · rw [ite_eq_left l, ite_eq_left l]
      have d := follow_did (input size table) number sound (steady l)
      rw [input_view] at d
      have e : followCall size w number (input size table) s.mem =
          follow (input size table) number s.mem := by unfold followCall; rw [after_eq]
      rw [← e] at d
      generalize followCall size w number (input size table) s.mem = m at d
      obtain ⟨d1, d2, d3, d4⟩ := d
      dsimp only
      rw [← d1]
      obtain ⟨a1, a2⟩ := answer_walk (m := m) rfl
      refine ⟨⟨sound, d2, a1.symm, ?_, fun x y => ?_⟩, d4⟩
      · rw [a2]
        by_cases z : answer m = .refused
        · rw [ite_eq_left z]; simp [z]
        · rw [ite_eq_right z]; simp [z]
      · simp only [decide_eq_true_eq] at x
        exact d3 y x
    · rw [ite_eq_right l, ite_eq_right l]
      exact ⟨⟨sound, rfl, rfl, rfl, nofun⟩, Nat.le_add_right _ _⟩

/-- The words after the volume was opened and these calls were made. -/
noncomputable def played (s : Sizes) (b : Boot) (calls : List Call) : State s.words :=
  calls.foldl (fun s c => c.made s) ⟨begun s b, false, .refused⟩

/-- The same by the specification. -/
def plays (g : Geometry) (calls : List Call) : Place :=
  calls.foldl (fun p c => c.next g p) ⟨.refused, none⟩

theorem opened_geometry {m : Mem w} {g : Geometry} (h : accepted m = some g) : geometry m = g := by
  unfold accepted at h
  split at h
  · exact Option.some.inj h
  · cases h

theorem played_did {s : Sizes} {b : Boot} {g : Geometry} (h : b.answer s = some g)
    (calls : List Call) : Tells b.blocks.toNat g (played s b calls) (plays g calls) := by
  have start : Tells b.blocks.toNat g (w := s.words) ⟨begun s b, false, .refused⟩ ⟨.refused, none⟩ :=
    ⟨(Spec.Fat.opened_sound h).1, opened_geometry ((begun_did s b).1.trans h), rfl, rfl, nofun⟩
  unfold played plays
  revert start
  generalize (⟨begun s b, false, .refused⟩ : State s.words) = x
  generalize (⟨.refused, none⟩ : Place) = y
  induction calls generalizing x y with
  | nil => exact id
  | cons c calls ih => intro t; exact ih _ _ (made_did t c).1

/-- What the caller is answered by the last of some calls. -/
noncomputable def told (s : Sizes) (b : Boot) (calls : List Call) (last : Call) : Next :=
  if (accepted (begun s b)).isSome then (last.made (played s b calls)).answer else .refused

/-- What it must be answered. -/
def tells (s : Sizes) (b : Boot) (calls : List Call) (last : Call) : Next :=
  match b.answer s with
  | some g => (last.next g (plays g calls)).answer
  | none => .refused

/-- How many rounds the last call made. -/
noncomputable def cost (s : Sizes) (b : Boot) (calls : List Call) (last : Call) : Nat :=
  if (accepted (begun s b)).isSome then
    spent (last.made (played s b calls)).mem - spent (played s b calls).mem
  else 0

theorem told_did (s : Sizes) (b : Boot) (calls : List Call) (last : Call) :
    told s b calls last = tells s b calls last ∧ cost s b calls last ≤ Spec.Fat.links := by
  unfold told tells cost
  rw [(begun_did s b).1]
  cases h : b.answer s with
  | none => exact ⟨rfl, Nat.zero_le _⟩
  | some g =>
    obtain ⟨d, r⟩ := made_did (played_did h calls) last
    exact ⟨d.answer, by simp only [Option.isSome_some, ite_true]; omega⟩

/-- The linked calls `lean_boot_fat_file`, `lean_boot_fat_directory` and `lean_boot_fat_follow`
beside their specification. The input is the first sector, the calls that were made since the
volume was opened, and the one that is answered. After a refusal the caller goes on only with a
new start. -/
noncomputable abbrev follower : LeanBoot.Core Sizes (Boot × List Call × Call) Next where
  specification s i := tells s i.1 i.2.1 i.2.2
  running s i := told s i.1 i.2.1 i.2.2
  rounds s i := cost s i.1 i.2.1 i.2.2
  budget _ := Spec.Fat.links

theorem follower_kept : follower.Promise where
  equal s i := (told_did s i.1 i.2.1 i.2.2).1
  bounded s i := (told_did s i.1 i.2.1 i.2.2).2

end LeanBoot.Core.Fat

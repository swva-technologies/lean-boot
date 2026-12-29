-- SPDX-License-Identifier: MIT
import LeanBoot.MemoryMap.Refinement.SetUp
import LeanBoot.MemoryMap.Refinement.Start

/-!
# Memory map: the linked calls

The linked calls beside their specification. The words of the map belong to the
firmware, so what a call finds in them is what the calls before it left. An input is therefore
a whole life: what the words held before anything was done, the calls that set up the map, the
calls that programs made, and one more. Every number in it is any 64-bit number.
-/

namespace LeanBoot.Core.MemoryMap

open LeanBoot.MemoryMap LeanBoot.Spec.MemoryMap
open Mem (word put)
open Rows

variable {w : UInt64} {m : Mem w} {s : State}

/-! ## Numbers -/

/-- The kind that a number names, if it names one. -/
def kind? (k : UInt64) : Option Kind :=
  if k = 0 then some .reserved
  else if k = 1 then some .loaderCode
  else if k = 2 then some .loaderData
  else if k = 3 then some .bootCode
  else if k = 4 then some .bootData
  else if k = 5 then some .runtimeCode
  else if k = 6 then some .runtimeData
  else if k = 7 then some .free
  else if k = 9 then some .acpiReclaim
  else if k = 10 then some .acpiNvs
  else if 0x70000000 ≤ k then some (.custom k.toNat)
  else none

theorem kind_some {k : UInt64} {kind : Kind} (h : kind? k = some kind) :
    KindFits kind ∧ k.toNat = number kind := by
  unfold kind? at h
  repeat' split at h
  all_goals cases h
  all_goals first
    | (subst_vars; exact ⟨trivial, rfl⟩)
    | (next x => exact ⟨⟨by simpa [UInt64.le_iff_toNat_le] using x, k.toNat_lt⟩, rfl⟩)

theorem kind_none {k : UInt64} (h : kind? k = none) : askable k = false := by
  unfold kind? at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  simp only [← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod] at *
  simp only [askable, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    bne_eq_false_iff_eq, ← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
    UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem kind_number {k : UInt64} {kind : Kind} (h : KindFits kind) (e : k.toNat = number kind) :
    kind? k = some kind := by
  have big : ∀ x : Nat, x < 7 ∨ x = 7 ∨ x = 9 ∨ x = 10 → k.toNat = x → k = UInt64.ofNat x := by
    intro x hx e; apply UInt64.toNat_inj.mp; rw [e, UInt64.toNat_ofNat']; omega
  cases kind with
  | custom n =>
    have h1 : 0x70000000 ≤ n := h.1
    simp only [number] at e
    unfold kind?
    simp only [← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, e]
    repeat rw [ite_eq_right (by omega)]
    rw [ite_eq_left (by omega)]
  | _ => rw [big _ (by simp [number]) e]; rfl

theorem named_fits {kind : Kind} (h : Named kind) : KindFits kind := by
  have := number_lt h
  cases kind with
  | custom n =>
    rcases h with h | h
    · cases h
    · simp only [Spec.MemoryMap.askable, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, by omega⟩
  | _ => trivial

/-- The place that a mode and an address name, if they name one. -/
def place? (mode address : UInt64) : Option Place :=
  if mode = 0 then some .any
  else if mode = 1 then some (.below address.toNat)
  else if mode = 2 then some (.exactly address.toNat)
  else none

theorem place_some {mode address : UInt64} {place : Place} (h : place? mode address = some place) :
    Says mode address place := by
  unfold place? at h
  repeat' split at h
  all_goals cases h
  all_goals simp_all [Says]

theorem place_none {mode address : UInt64} (h : place? mode address = none) : ¬ mode ≤ 2 := by
  unfold place? at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  simp only [← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod] at *
  omega

/-! ## Reading the words -/

/-- The owner that a number names. -/
def ownerOf : Nat → Owner
  | 0 => .free
  | 1 => .own
  | 2 => .pages
  | _ => .block

/-- The run in place `i`. -/
noncomputable def runAt (m : Mem w) (i : Nat) : Run where
  first := (m.read (32 + 4 * i)).toNat
  count := (m.read (32 + 4 * i + 1)).toNat
  kind := (kind? (m.read (32 + 4 * i + 2) % 4294967296)).getD .free
  owner := ownerOf ((m.read (32 + 4 * i + 2)).toNat / 4294967296)
  asked := (m.read (32 + 4 * i + 3)).toNat

/-- The state in the words. -/
noncomputable def state (m : Mem w) : State where
  runs := (List.range (m.read 2).toNat).map (runAt m)
  key := (m.read 3).toNat
  ended := decide (m.read 4 ≠ 0)

/-- The reply in the words. -/
noncomputable def reply (m : Mem w) : Reply :=
  if m.read 0 = 0 then if m.read 1 = 0 then .done else .block (m.read 1).toNat
  else if m.read 0 = 1 then .refused .invalidParameter
  else if m.read 0 = 2 then .refused .outOfResources
  else if m.read 0 = 3 then .refused .notFound
  else .refused .ended

/-- The entry in the words, if they show one. -/
noncomputable def shown (m : Mem w) : Option Entry :=
  if m.read 0 = 0 then
    some ⟨(kind? (m.read 8)).getD .free, ⟨(m.read 9).toNat / 4096, (m.read 10).toNat⟩,
      (m.read 11).toNat⟩
  else none

theorem runAt_eq {i : Nat} {r : Run} (a : At m i r) (h : Named r.kind) : runAt m i = r := by
  have a0 := a 0 (by decide)
  have a1 := a 1 (by decide)
  have a2 := a 2 (by decide)
  have a3 := a 3 (by decide)
  simp only [field, Nat.add_zero] at a0 a1 a2 a3
  have n := number_lt h
  have hk : (m.read (32 + 4 * i + 2) % 4294967296).toNat = number r.kind := by
    simp only [UInt64.toNat_mod, a2, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have ho : (m.read (32 + 4 * i + 2)).toNat / 4294967296 = ownerNumber r.owner := by omega
  unfold runAt
  rw [a0, a1, a3, kind_number (named_fits h) hk, ho]
  obtain ⟨first, count, kind, owner, asked⟩ := r
  cases owner <;> rfl

theorem state_eq (g : Good (room w) s) (hh : Holds m s) : state m = s := by
  have e : (List.range (m.read 2).toNat).map (runAt m) = s.runs := by
    rw [hh.count]
    refine List.ext_getElem (by simp) fun i h h' => ?_
    have a := hh.lays i h'
    rw [Nat.zero_add] at a
    simp only [List.getElem_map, List.getElem_range]
    exact runAt_eq a (g.sound _ (List.getElem_mem h')).named
  unfold state
  rw [e, hh.key, hh.ended]
  obtain ⟨runs, key, ended⟩ := s
  cases ended <;> simp

theorem reply_eq {r : Reply} (h : Replies m r) : reply m = r := by
  unfold reply
  cases r with
  | done => rw [ite_eq_left h.1, ite_eq_left h.2]
  | block a =>
    obtain ⟨h0, h1, ne⟩ := h
    rw [ite_eq_left h0, ite_eq_right fun x => ne (by rw [← h1, x]; rfl), h1]
  | refused why =>
    have h : m.read 0 = status why := h
    rw [h]; cases why <;> rfl

theorem Answers.eq {m m' : Mem w} {n : Nat} {x : State × Reply} (h : Answers m m' n x)
    (g : Good (room w) x.1) : (state m', reply m') = x := by
  rw [state_eq g h.holds, reply_eq h.replies]

theorem shown_eq {e : Entry} (h : Shown m e) (fits : KindFits e.kind) : shown m = some e := by
  unfold shown
  rw [ite_eq_left h.status, kind_number fits h.kind, h.start, h.length, h.attributes]
  simp

/-! ## Setting up -/

/-- A call that sets up the map, in words. -/
inductive Prepare where
  /-- `lean_boot_memory_add`. -/
  | add (start length : UInt64)
  /-- `lean_boot_memory_take`. -/
  | take (start length kind : UInt64)

/-- The linked call. -/
def Prepare.run (m : Mem w) : Prepare → Mem w
  | .add start length => MemoryMap.add m start length
  | .take start length kind => MemoryMap.take m start length kind

/-- What it should do. -/
def Prepare.means (room : Nat) (s : State) : Prepare → State × Reply
  | .add start length => Spec.MemoryMap.add room s ⟨start.toNat, length.toNat⟩
  | .take start length kind => match kind? kind with
    | some kind => Spec.MemoryMap.take room s ⟨start.toNat, length.toNat⟩ kind
    | none => (s, .refused .invalidParameter)

theorem Prepare.shows (g : Good (room w) s) (hh : Holds m s) (p : Prepare) :
    Answers m (p.run m) (takeRounds w) (p.means (room w) s) := by
  cases p with
  | add start length =>
    have a := add_shows g hh start length
    refine ⟨a.holds, a.replies, Nat.le_trans a.rounds (Nat.add_le_add_left ?_ _)⟩
    unfold takeRounds
    rw [Nat.succ_mul (room w)]
    exact Nat.le_trans (Nat.le_succ (3 * room w)) (Nat.le_add_left _ _)
  | take start length kind =>
    unfold Prepare.run Prepare.means
    dsimp only
    cases e : kind? kind with
    | some k => exact take_shows g hh (kind_some e).1 (kind_some e).2
    | none =>
      refine Answers.cleared ?_
      simp only [MemoryMap.take, kind_none e, Bool.false_eq_true, false_and, ite_false]
      exact refuse (clear hh).1 .invalidParameter 1 rfl (Nat.le_add_right _ _)

/-! Setting up keeps the map good, refused or not. -/

theorem takeDown_good {room : Nat} {kind : Kind} (ha : Spec.MemoryMap.askable kind = true)
    (hk : kind.isRuntime = false) {first : Nat} (most : Nat) : ∀ {s : State} {stop : Nat},
    Good room s → Quiet s → Good room (takeDown room kind first most stop s).1 ∧
      Quiet (takeDown room kind first most stop s).1 := by
  induction most with
  | zero => exact fun g q => ⟨g, q⟩
  | succ most ih =>
    intro s stop g q
    unfold takeDown
    split
    next => exact ⟨g, q⟩
    next i r e =>
      obtain ⟨hr, t⟩ := found_in e
      simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at t
      obtain ⟨t1, t2, t3, t4⟩ := t
      have sr := g.sound r hr
      have := sr.full
      have low := sr.low
      have hs : r.stop = r.first + r.count := rfl
      have sound : Sound ⟨max r.first first, min r.stop stop - max r.first first, kind, .own, 0⟩ :=
        ⟨by simp only; omega, by simp only [Run.stop] at *; omega, .inr ha,
          by simp [askable_not_free ha], by simp, by simp, by simp, by simp,
          fun k => by rw [hk] at k; cases k⟩
      simp only
      rcases change_did (reply := .done) g e sound
        ⟨by simp only; omega, by simp only [Run.stop] at *; omega, .inl (sr.plain (.inl t1))⟩
        (fun k => by rw [sr.free.mp t1] at k; cases k) with x | ⟨s', x, c⟩
      · rw [x]; exact ⟨g, q⟩
      · rw [x]; exact ih c.good (c.quiet q (.inr rfl))

theorem take_good {room : Nat} (g : Good room s) (q : Quiet s) (range : Span) (kind : Kind) :
    Good room (Spec.MemoryMap.take room s range kind).1 ∧
      Quiet (Spec.MemoryMap.take room s range kind).1 := by
  unfold Spec.MemoryMap.take
  split
  next c =>
    split
    · exact ⟨g, q⟩
    · exact takeDown_good c.1 (by simpa using c.2) _ g q
  next => exact ⟨g, q⟩

theorem add_good {room : Nat} (g : Good room s) (q : Quiet s) (range : Span) :
    Good room (Spec.MemoryMap.add room s range).1 ∧
      Quiet (Spec.MemoryMap.add room s range).1 := by
  by_cases h : (Spec.MemoryMap.add room s range).2 = .done
  · exact ⟨(add_did g q range h).good, (add_did g q range h).quiet⟩
  · have : (Spec.MemoryMap.add room s range).1 = s := by
      unfold Spec.MemoryMap.add at h ⊢
      dsimp only at h ⊢
      split at h
      next => exact absurd rfl h
      next c =>
        rw [ite_eq_right c]
        split at h
        next c => rw [ite_eq_left c]
        next c =>
          rw [ite_eq_right c]
          split at h
          next => exact absurd rfl h
          next c => rw [ite_eq_right c]
    rw [this]; exact ⟨g, q⟩

theorem Prepare.good {room : Nat} (g : Good room s) (q : Quiet s) (p : Prepare) :
    Good room (p.means room s).1 ∧ Quiet (p.means room s).1 := by
  cases p with
  | add start length => exact add_good g q _
  | take start length kind =>
    unfold Prepare.means
    dsimp only
    split
    · exact take_good g q _ _
    · exact ⟨g, q⟩

/-! ## The calls that programs make -/

/-- A call that a program makes, in words. -/
inductive Ask where
  /-- `lean_boot_memory_allocate_pages`. -/
  | allocatePages (kind mode address count : UInt64)
  /-- `lean_boot_memory_free_pages`. -/
  | freePages (address count : UInt64)
  /-- `lean_boot_memory_allocate_pool`. -/
  | allocatePool (kind bytes : UInt64)
  /-- `lean_boot_memory_free_pool`. -/
  | freePool (address : UInt64)
  /-- `lean_boot_memory_exit`. -/
  | exit (key : UInt64)

/-- The linked call. -/
def Ask.run (m : Mem w) : Ask → Mem w
  | .allocatePages kind mode address count => MemoryMap.allocatePages m kind mode address count
  | .freePages address count => MemoryMap.freePages m address count
  | .allocatePool kind bytes => MemoryMap.allocatePool m kind bytes
  | .freePool address => MemoryMap.freePool m address
  | .exit key => MemoryMap.exit m key

/-- The call of the specification that the words name, if they name one. -/
def Ask.call? : Ask → Option Call
  | .allocatePages kind mode address count =>
    match kind? kind, place? mode address with
    | some kind, some place => some (.allocatePages kind place count.toNat)
    | _, _ => none
  | .freePages address count => some (.freePages address.toNat count.toNat)
  | .allocatePool kind bytes => (kind? kind).map (.allocatePool · bytes.toNat)
  | .freePool address => some (.freePool address.toNat)
  | .exit key => some (.exit key.toNat)

/-- What it should do. -/
def Ask.means (room : Nat) (s : State) (a : Ask) : State × Reply :=
  match a.call? with
  | some call => step room s call
  | none => s.misfit

theorem misfit_shows (hh : Holds m s) {v : UInt64} (h : v = if s.ended then 4 else 1) :
    Answers m (put (put m 1 0) 0 v) (callRounds w) s.misfit := by
  unfold State.misfit
  refine refuse (clear hh).1 _ v ?_ (by simp)
  rw [h]; cases s.ended <;> rfl

theorem Ask.shows (g : Good (room w) s) (hh : Holds m s) (a : Ask) :
    Answers m (a.run m) (callRounds w) (a.means (room w) s) := by
  have live := live_word (clear hh).2.2
  cases a with
  | allocatePages kind mode address count =>
    unfold Ask.run Ask.means Ask.call?
    have bad : (askable kind = true ∧ count ≠ 0 ∧ mode ≤ 2) = False →
        Answers m (MemoryMap.allocatePages m kind mode address count) (callRounds w) s.misfit := by
      intro n
      have : MemoryMap.allocatePages m kind mode address count =
          put (put m 1 0) 0 (if s.ended then 4 else 1) := by
        simp only [MemoryMap.allocatePages, live, n]
        cases s.ended <;> simp
      rw [this]; exact misfit_shows hh rfl
    dsimp only
    cases ek : kind? kind with
    | none => exact bad (by simp [kind_none ek])
    | some k =>
      cases ep : place? mode address with
      | none => exact bad (by simp [place_none ep])
      | some p => exact allocatePages_shows g hh (kind_some ek).1 (kind_some ek).2 (place_some ep)
  | freePages address count => exact freePages_shows g hh address count
  | allocatePool kind bytes =>
    unfold Ask.run Ask.means Ask.call?
    dsimp only
    cases ek : kind? kind with
    | none =>
      have : MemoryMap.allocatePool m kind bytes =
          put (put m 1 0) 0 (if s.ended then 4 else 1) := by
        simp only [MemoryMap.allocatePool, live, kind_none ek]
        cases s.ended <;> simp
      show Answers m (MemoryMap.allocatePool m kind bytes) _ s.misfit
      rw [this]; exact misfit_shows hh rfl
    | some k => exact allocatePool_shows g hh (kind_some ek).1 (kind_some ek).2
  | freePool address => exact freePool_shows g hh address
  | exit key => exact exit_shows hh key

theorem Ask.good {room : Nat} (g : Good room s) (a : Ask) : Good room (a.means room s).1 := by
  unfold Ask.means
  split
  · exact step_good g _
  · exact g

/-! ## Beside the specification -/

/-- How much memory the firmware keeps for the map. -/
structure Sizes where
  /-- In words. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat

/-- What was done with the words so far. -/
structure Life where
  /-- What they held before. -/
  earlier : Nat → UInt64
  /-- The calls that set up the map. -/
  prepared : List Prepare
  /-- The calls that programs made. -/
  asked : List Ask

/-- The words before anything was done. -/
def Sizes.mem (c : Sizes) (earlier : Nat → UInt64) : Mem c.words :=
  .holding (Array.ofFn fun i : Fin c.words.toNat => earlier i) (by simp) c.enough

/-- The words after the calls that set up the map. -/
def Life.begun (l : Life) (c : Sizes) : Mem c.words :=
  l.prepared.foldl Prepare.run (fresh (c.mem l.earlier))

/-- The words after all the calls. -/
def Life.now (l : Life) (c : Sizes) : Mem c.words := l.asked.foldl Ask.run (l.begun c)

/-- The state that the first calls should lead to. -/
def Life.begins (l : Life) (room : Nat) : State :=
  l.prepared.foldl (fun s p => (p.means room s).1) Spec.MemoryMap.fresh

/-- The state that they all should lead to. -/
def Life.leads (l : Life) (room : Nat) : State :=
  l.asked.foldl (fun s a => (a.means room s).1) (l.begins room)

theorem fresh_good (room : Nat) : Good room Spec.MemoryMap.fresh :=
  ⟨by simp [Spec.MemoryMap.fresh], by simp [Spec.MemoryMap.fresh, Ordered], trivial,
    by simp [Spec.MemoryMap.fresh], by simp [Spec.MemoryMap.fresh]⟩

theorem prepared_right (l : List Prepare) : ∀ {m : Mem w} {s : State}, Good (room w) s → Quiet s →
    Holds m s → Good (room w) (l.foldl (fun s p => (p.means (room w) s).1) s) ∧
      Holds (l.foldl Prepare.run m) (l.foldl (fun s p => (p.means (room w) s).1) s) := by
  induction l with
  | nil => exact fun g _ h => ⟨g, h⟩
  | cons p l ih => exact fun g q h => ih (p.good g q).1 (p.good g q).2 (p.shows g h).holds

theorem asked_right (l : List Ask) : ∀ {m : Mem w} {s : State}, Good (room w) s →
    Holds m s → Good (room w) (l.foldl (fun s a => (a.means (room w) s).1) s) ∧
      Holds (l.foldl Ask.run m) (l.foldl (fun s a => (a.means (room w) s).1) s) := by
  induction l with
  | nil => exact fun g h => ⟨g, h⟩
  | cons a l ih => exact fun g h => ih (a.good g) (a.shows g h).holds

theorem Life.begun_right (l : Life) (c : Sizes) :
    Good (room c.words) (l.begins (room c.words)) ∧ Holds (l.begun c) (l.begins (room c.words)) :=
  prepared_right _ (fresh_good _) (by simp [Quiet, Spec.MemoryMap.fresh]) (fresh_shows _).holds

theorem Life.now_right (l : Life) (c : Sizes) :
    Good (room c.words) (l.leads (room c.words)) ∧ Holds (l.now c) (l.leads (room c.words)) :=
  asked_right _ (l.begun_right c).1 (l.begun_right c).2

/-- The linked calls `lean_boot_memory_start`, `lean_boot_memory_add` and
`lean_boot_memory_take`: one more call that sets up the map. A life that has none before it
covers the first, which has no loop. -/
noncomputable def preparer : LeanBoot.Core Sizes (Life × Prepare) (State × Reply) where
  specification c x := x.2.means (room c.words) (x.1.begins (room c.words))
  running c x := (state (x.2.run (x.1.begun c)), reply (x.2.run (x.1.begun c)))
  rounds c x := (x.2.run (x.1.begun c)).rounds - (x.1.begun c).rounds
  budget c := takeRounds c.words

/-- The five linked calls that programs reach: one more of them after a whole life. -/
noncomputable def caller : LeanBoot.Core Sizes (Life × Ask) (State × Reply) where
  specification c x := x.2.means (room c.words) (x.1.leads (room c.words))
  running c x := (state (x.2.run (x.1.now c)), reply (x.2.run (x.1.now c)))
  rounds c x := (x.2.run (x.1.now c)).rounds - (x.1.now c).rounds
  budget c := callRounds c.words

/-- The linked call `lean_boot_memory_entry`: the state it leaves and the entry it shows. It
has no loop. -/
noncomputable def shower : LeanBoot.Core Sizes (Life × UInt64) (State × Option Entry) where
  specification c x := (x.1.leads (room c.words), (x.1.leads (room c.words)).map[x.2.toNat]?)
  running c x := (state (entry (x.1.now c) x.2), shown (entry (x.1.now c) x.2))
  rounds c x := (entry (x.1.now c) x.2).rounds - (x.1.now c).rounds
  budget _ := 0

theorem preparer_kept : preparer.Promise where
  equal c x := by
    obtain ⟨g, h⟩ := x.1.begun_right c
    have q : Quiet (x.1.begins (room c.words)) := by
      have : ∀ (l : List Prepare) (s : State), Good (room c.words) s → Quiet s →
          Quiet (l.foldl (fun s p => (p.means (room c.words) s).1) s) := by
        intro l
        induction l with
        | nil => exact fun _ _ q => q
        | cons p l ih => exact fun s g q => ih _ (p.good g q).1 (p.good g q).2
      exact this _ _ (fresh_good _) (by simp [Quiet, Spec.MemoryMap.fresh])
    exact (x.2.shows g h).eq (x.2.good g q).1
  bounded c x := by
    obtain ⟨g, h⟩ := x.1.begun_right c
    have := (x.2.shows g h).rounds
    simp only [preparer]; omega

theorem caller_kept : caller.Promise where
  equal c x := by
    obtain ⟨g, h⟩ := x.1.now_right c
    exact (x.2.shows g h).eq (x.2.good g)
  bounded c x := by
    obtain ⟨g, h⟩ := x.1.now_right c
    have := (x.2.shows g h).rounds
    simp only [caller]; omega

theorem shower_kept : shower.Promise where
  equal c x := by
    obtain ⟨g, h⟩ := x.1.now_right c
    obtain ⟨h1, -, h2⟩ := entry_shows g h x.2
    simp only [shower]
    rw [state_eq g h1]
    congr 1
    cases e : (x.1.leads (room c.words)).map[x.2.toNat]? with
    | none =>
      rw [e] at h2
      unfold shown
      rw [ite_eq_right fun y => by rw [show Mem.read _ 0 = 3 from h2] at y; exact absurd y (by decide)]
    | some a =>
      rw [e] at h2
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? e)
      exact shown_eq h2 (named_fits (g.sound r hr).named)
  bounded c x := by
    obtain ⟨g, h⟩ := x.1.now_right c
    have := (entry_shows g h x.2).2.1
    simp only [shower]; omega

end LeanBoot.Core.MemoryMap

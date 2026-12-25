-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.MemoryMap.SetUp

/-!
# Memory map: the core that runs keeps the promises

First the linked calls beside their specification. The words of the map belong to the
firmware, so what a call finds in them is what the calls before it left. An input is therefore
a whole life: what the words held before anything was done, the calls that set up the map, the
calls that programs made, and one more. Every number in it is any 64-bit number.

Then the core as a machine, for the promises of `LeanBoot.MemoryMap.Promise`.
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
  ⟨Array.ofFn fun i : Fin c.words.toNat => earlier i, by simp, c.enough, 0⟩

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

/-! ## The core as a machine -/

/-- Words that hold a state. -/
def Sizes.hold (c : Sizes) (s : State) : Mem c.words :=
  c.mem fun j => UInt64.ofNat <|
    if j = 2 then s.runs.length
    else if j = 3 then s.key
    else if j = 4 then if s.ended then 1 else 0
    else if j < 32 then 0
    else match s.runs[(j - 32) / 4]? with
      | some r => field r ((j - 32) % 4)
      | none => 0

theorem field_lt {r : Run} (h : Sound r) (k : Nat) : field r k < 2 ^ 64 := by
  have low := h.low
  have full := h.full
  have n := number_lt h.named
  have o := ownerNumber_lt r.owner
  simp only [Run.stop, pageLimit] at low
  have a : r.asked < 2 ^ 64 := by
    by_cases f : r.owner = .free ∨ r.owner = .own
    · rw [h.plain f]; decide
    · cases ho : r.owner with
      | free => simp [ho] at f
      | own => simp [ho] at f
      | pages =>
        by_cases x : Spec.MemoryMap.grain r.kind = 1
        · rw [h.small ho x]; decide
        · have := h.large ho x; omega
      | block => have := h.block ho; omega
  unfold field
  split <;> omega

theorem hold_holds (c : Sizes) (g : Good (room c.words) s) : Holds (c.hold s) s := by
  have fits := g.fits
  have enough := c.enough
  have lt := c.words.toNat_lt
  unfold room at fits
  have at_ : ∀ j, j < c.words.toNat → ∀ v, v < 2 ^ 64 →
      (if j = 2 then s.runs.length else if j = 3 then s.key
        else if j = 4 then if s.ended then 1 else 0
        else if j < 32 then 0
        else match s.runs[(j - 32) / 4]? with
          | some r => field r ((j - 32) % 4)
          | none => 0) = v → ((c.hold s).read j).toNat = v := by
    intro j hj v hv e
    simp only [Sizes.hold, Sizes.mem, Mem.read, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      dite_eq_left hj, Option.getD_some, UInt64.toNat_ofNat', e]
    exact Nat.mod_eq_of_lt hv
  refine ⟨at_ 2 (by omega) _ (by omega) rfl, at_ 3 (by omega) _ g.key rfl, ?_, fun i hi k hk => ?_⟩
  · apply UInt64.toNat_inj.mp
    rw [at_ 4 (by omega) (if s.ended then 1 else 0) (by split <;> decide) rfl]
    cases s.ended <;> rfl
  · refine at_ _ (by omega) _ (field_lt (g.sound _ (List.getElem_mem hi)) k) ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show (32 + 4 * (0 + i) + k - 32) / 4 = i by omega,
      show (32 + 4 * (0 + i) + k - 32) % 4 = k by omega, List.getElem?_eq_getElem hi]

/-- A kind's number, in a word. -/
def kindWord (kind : Kind) : UInt64 := UInt64.ofNat (number kind)

theorem kindWord_eq {kind : Kind} (h : KindFits kind) : kind? (kindWord kind) = some kind := by
  refine kind_number h ?_
  rw [kindWord, UInt64.toNat_ofNat']
  refine Nat.mod_eq_of_lt ?_
  cases kind with
  | custom n => exact h.2
  | _ => simp [number]

/-- A call in words. -/
def words : Call → Ask
  | .allocatePages kind .any count => .allocatePages (kindWord kind) 0 0 (UInt64.ofNat count)
  | .allocatePages kind (.below address) count =>
    .allocatePages (kindWord kind) 1 (UInt64.ofNat address) (UInt64.ofNat count)
  | .allocatePages kind (.exactly address) count =>
    .allocatePages (kindWord kind) 2 (UInt64.ofNat address) (UInt64.ofNat count)
  | .freePages address count => .freePages (UInt64.ofNat address) (UInt64.ofNat count)
  | .allocatePool kind bytes => .allocatePool (kindWord kind) (UInt64.ofNat bytes)
  | .freePool address => .freePool (UInt64.ofNat address)
  | .exit key => .exit (UInt64.ofNat key)

theorem ofNat_eq {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem words_call {call : Call} (h : Fits call) : (words call).call? = some call := by
  cases call with
  | allocatePages kind place count =>
    cases place with
    | any =>
      simp only [words, Ask.call?, kindWord_eq h.1, ofNat_eq h.2]; rfl
    | below a =>
      simp only [words, Ask.call?, kindWord_eq h.1, ofNat_eq h.2.2, place?]
      rw [ite_eq_right (by decide), ite_eq_left trivial, ofNat_eq h.2.1]
    | exactly a =>
      simp only [words, Ask.call?, kindWord_eq h.1, ofNat_eq h.2.2, place?]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left trivial, ofNat_eq h.2.1]
  | freePages a n => simp only [words, Ask.call?, ofNat_eq h.1, ofNat_eq h.2]
  | allocatePool kind bytes =>
    simp only [words, Ask.call?, kindWord_eq h.1, ofNat_eq h.2, Option.map_some]
  | freePool a => simp only [words, Ask.call?, ofNat_eq h]
  | exit key => simp only [words, Ask.call?, ofNat_eq h]

/-- What a linked call that sets up the map does to a state. A range or a kind that no
64-bit number gives is refused. -/
noncomputable def Sizes.prepare (c : Sizes) (s : State) (p : Prepare) : State × Reply :=
  (state (p.run (c.hold s)), reply (p.run (c.hold s)))

/-- Adding a range with the linked call. -/
noncomputable def Sizes.add (c : Sizes) (s : State) (range : Span) : State × Reply :=
  if range.start < 2 ^ 64 ∧ range.length < 2 ^ 64 then
    c.prepare s (.add (UInt64.ofNat range.start) (UInt64.ofNat range.length))
  else (s, .refused .invalidParameter)

/-- Taking a range with the linked call. -/
noncomputable def Sizes.take (c : Sizes) (s : State) (range : Span) (kind : Kind) : State × Reply :=
  if range.start < 2 ^ 64 ∧ range.length < 2 ^ 64 ∧ KindFits kind then
    c.prepare s (.take (UInt64.ofNat range.start) (UInt64.ofNat range.length) (kindWord kind))
  else (s, .refused .invalidParameter)

/-- The memory services that run. They start with the linked calls that set up the map, and
each step is a linked call on words that hold the state. No program can pass a number of more
than 64 bits, so there is nothing to run for a call that has one. -/
noncomputable def services (c : Sizes) : Machine where
  State := State
  start := Starts (setUp c.add c.take)
  step s call :=
    if Fits call then
      (state ((words call).run (c.hold s)), reply ((words call).run (c.hold s)))
    else s.misfit
  map := State.map
  key := State.key
  ended := State.ended
  paged := State.Paged
  blocks := State.blocks
  pool := State.Pool
  capacity := room c.words

theorem services_step (c : Sizes) (g : Good (room c.words) s) (call : Call) :
    (services c).step s call = (model (room c.words)).step s call := by
  by_cases f : Fits call
  · refine (ite_eq_left f).trans (Eq.trans ?_ (ite_eq_left f).symm)
    rw [((words call).shows g (hold_holds c g)).eq ((words call).good g)]
    simp only [Ask.means, words_call f]
    rfl
  · exact (ite_eq_right f).trans (ite_eq_right f).symm

theorem prepare_eq (c : Sizes) (g : Good (room c.words) s) (q : Quiet s) (p : Prepare) :
    c.prepare s p = p.means (room c.words) s :=
  (p.shows g (hold_holds c g)).eq (p.good g q).1

theorem add_eq (c : Sizes) (g : Good (room c.words) s) (q : Quiet s) (range : Span)
    (h : (c.add s range).2 = .done) : c.add s range = Spec.MemoryMap.add (room c.words) s range := by
  unfold Sizes.add at *
  split at h
  next f =>
    rw [ite_eq_left f, prepare_eq c g q]
    simp only [Prepare.means, ofNat_eq f.1, ofNat_eq f.2]
  next => cases h

theorem take_eq (c : Sizes) (g : Good (room c.words) s) (q : Quiet s) (range : Span) (kind : Kind)
    (h : (c.take s range kind).2 = .done) :
    c.take s range kind = Spec.MemoryMap.take (room c.words) s range kind := by
  unfold Sizes.take at *
  split at h
  next f =>
    rw [ite_eq_left f, prepare_eq c g q]
    simp only [Prepare.means, ofNat_eq f.1, ofNat_eq f.2.1, kindWord_eq f.2.2]
  next => cases h

/-- Two ways to make every step of a start agree if the first is never refused. -/
theorem fold_agrees {α : Type} {f f' : State → α → State × Reply} {P : State → Prop}
    (h : ∀ s a, P s → (f s a).2 = .done → f s a = f' s a ∧ P (f s a).1) (l : List α) :
    ∀ x : State × Reply, P x.1 →
      (l.foldl (fun x a => if x.2 = .done then f x.1 a else x) x).2 = .done →
      l.foldl (fun x a => if x.2 = .done then f x.1 a else x) x =
        l.foldl (fun x a => if x.2 = .done then f' x.1 a else x) x ∧
      P (l.foldl (fun x a => if x.2 = .done then f x.1 a else x) x).1 := by
  induction l with
  | nil => exact fun _ p _ => ⟨rfl, p⟩
  | cons a l ih =>
    intro x p d
    have x0 : x.2 = .done := fold_refused _ (fun x a y => ite_eq_right y) (a :: l) d
    simp only [List.foldl_cons, ite_eq_left x0] at d ⊢
    have x1 := fold_refused _ (fun x a y => ite_eq_right y) l d
    obtain ⟨e, p'⟩ := h x.1 a p x1
    rw [← e]
    exact ih _ p' d

theorem services_start (c : Sizes) {mem : Memory} (h : (services c).start mem s) :
    (model (room c.words)).start mem s := by
  obtain ⟨rams, takes, e, r⟩ := h
  refine ⟨rams, takes, ?_, r⟩
  have d : (setUp c.add c.take rams takes).2 = .done := by rw [e]
  unfold setUp at d e ⊢
  have d1 := fold_refused _ (fun x a y => ite_eq_right y) _ d
  obtain ⟨e1, p1⟩ := fold_agrees (P := fun s => Good (room c.words) s ∧ Quiet s)
    (f' := Spec.MemoryMap.add (room c.words))
    (fun s a p x => by
      have y := add_eq c p.1 p.2 a x
      exact ⟨y, by rw [y]; exact add_good p.1 p.2 a⟩) rams (Spec.MemoryMap.fresh, .done)
    ⟨fresh_good _, by simp [Quiet, Spec.MemoryMap.fresh]⟩ d1
  obtain ⟨e2, -⟩ := fold_agrees (P := fun s => Good (room c.words) s ∧ Quiet s)
    (f := fun s (t : Span × Kind) => c.take s t.1 t.2)
    (f' := fun s (t : Span × Kind) => Spec.MemoryMap.take (room c.words) s t.1 t.2)
    (fun s a p x => by
      have y := take_eq c p.1 p.2 a.1 a.2 x
      exact ⟨y, by simp only [y]; exact take_good p.1 p.2 a.1 a.2⟩) takes _ p1 d
  rw [← e1]
  exact e2.symm.trans e

/-- Every state that the running services reach, the specification reaches. -/
theorem services_reach (c : Sizes) {mem : Memory}
    (h : Reachable ((services c).start mem) (services c).step s) :
    Reachable ((model (room c.words)).start mem) (model (room c.words)).step s := by
  induction h with
  | start h => exact .start (services_start c h)
  | step call _ ih =>
    have := (always ih).good
    rw [services_step c this]
    exact .step call ih

/-- The memory services that run keep every promise. -/
theorem services_kept (c : Sizes) : LeanBoot.MemoryMap.Promise (services c) := by
  have k := model_kept (room c.words)
  have eq : ∀ {mem s}, Reachable ((services c).start mem) (services c).step s → ∀ call,
      (services c).step s call = (model (room c.words)).step s call :=
    fun h => services_step c (always (services_reach c h)).good
  exact {
    starts_empty := fun mem s h => k.starts_empty mem s (services_start c h)
    own_kept := fun mem s p h o => by
      obtain ⟨h1, h2, h3⟩ := k.own_kept mem s p (services_reach c h) o
      exact ⟨h1, h2, fun call kind x => by rw [eq h]; exact h3 call kind x⟩
    fits := fun mem s h => k.fits mem s (services_reach c h)
    entries_apart := fun mem s h => k.entries_apart mem s (services_reach c h)
    covers_ram := fun mem s h => k.covers_ram mem s (services_reach c h)
    handed_out_once := fun mem s call a h => by
      rw [eq h]; exact k.handed_out_once mem s call a (services_reach c h)
    hands_over := fun mem s call h => by
      rw [eq h]; exact k.hands_over mem s call (services_reach c h)
    pool_from_free := fun mem s call p h => by
      rw [eq h]; exact k.pool_from_free mem s call p (services_reach c h)
    kind_right := fun mem s call h => by
      rw [eq h]; exact k.kind_right mem s call (services_reach c h)
    placed := fun mem s kind count a limit h => by
      rw [eq h, eq h]; exact k.placed mem s kind count a limit (services_reach c h)
    live_not_free := fun mem s h => k.live_not_free mem s (services_reach c h)
    aligned := fun mem s call a h => by
      rw [eq h]; exact k.aligned mem s call a (services_reach c h)
    stale_key := fun mem s key h => by
      rw [eq h]; exact k.stale_key mem s key (services_reach c h)
    ends_at_exit := fun mem s call h => by
      rw [eq h]; exact k.ends_at_exit mem s call (services_reach c h)
    ended_refuses := fun mem s call h => by
      rw [eq h]; exact k.ended_refuses mem s call (services_reach c h)
    keys_grow := fun mem s call h => by
      rw [eq h]; exact k.keys_grow mem s call (services_reach c h)
    refused_unchanged := fun mem s call why h => by
      rw [eq h]; exact k.refused_unchanged mem s call why (services_reach c h)
    frame_rule := fun mem s h => k.frame_rule mem s (services_reach c h)
    gives_what_it_has := fun mem s kind first count h => by
      rw [eq h]; exact k.gives_what_it_has mem s kind first count (services_reach c h) }

/-- The size that the firmware uses. -/
def Sizes.firmware : Sizes := ⟨UInt64.ofNat (32 + 4 * entries), by decide⟩

end LeanBoot.Core.MemoryMap

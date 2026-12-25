-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Handles
import LeanBoot.Refinement.Handles.Safe
import LeanBoot.Refinement.Rows

/-!
# Handles and protocols: the core that runs keeps the promises

First each loop, then each linked call beside its specification, and last the table as a
machine. As with the memory map, the words are the firmware's own. So an input of the core is a
whole life: what the words held at first, the calls so far, and one more, with any numbers.
-/

namespace LeanBoot.Core.Handles

open LeanBoot.Handles LeanBoot.Spec.Handles
open Mem (word put)
open Rows

variable {w : UInt64} {m m' : Mem w}

/-! ## Reading the words -/

/-- The row in place `i`. -/
noncomputable def rowAt (m : Mem w) (i : Nat) : Entry :=
  ⟨m.read (32 + 4 * i), (m.read (32 + 4 * i + 1), m.read (32 + 4 * i + 2)),
    (m.read (32 + 4 * i + 3)).toNat⟩

/-- How many rows there are. -/
noncomputable def count (m : Mem w) : Nat := (m.read 2).toNat

/-- The rows in the words. -/
noncomputable def rows (m : Mem w) : List Entry := (List.range (count m)).map (rowAt m)

/-- The state in the words. -/
noncomputable def state (m : Mem w) : State := ⟨rows m, m.read 3⟩

/-- What a call answers in the words, if `good` is its answer once it is done. -/
noncomputable def answer (m : Mem w) (good : Answer) : Answer :=
  if m.read 0 = 0 then good
  else if m.read 0 = 1 then .unknown
  else if m.read 0 = 2 then .missing
  else if m.read 0 = 3 then .taken
  else .full

@[simp] theorem rows_length : (rows m).length = count m := by simp [rows]

theorem rows_get {i : Nat} (h : i < (rows m).length) : (rows m)[i] = rowAt m i := by
  simp [rows]

theorem rows_eq {l : List Entry} (h : count m = l.length)
    (e : ∀ i, (h : i < l.length) → rowAt m i = l[i]) : rows m = l := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  rw [rows_get]; exact e i h2

theorem rowAt_write {i h a b n : UInt64} {c : i < slots w} (j : Nat) :
    rowAt (write m i h a b n c) j = if j = i.toNat then ⟨h, (a, b), n.toNat⟩ else rowAt m j := by
  unfold rowAt
  simp only [write_read]
  by_cases e : j = i.toNat
  · subst e
    simp
  · simp only [ite_eq_right e]
    repeat rw [ite_eq_right (by omega)]

theorem rowAt_same (h : ∀ j, 32 ≤ j → m'.read j = m.read j) (i : Nat) : rowAt m' i = rowAt m i := by
  unfold rowAt
  rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

/-- A call that touches only words of its own leaves the table as it was. -/
theorem state_same (h : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 5 → m'.read j = m.read j) : state m' = state m := by
  have h2 := h 2 (by decide) (by decide) (by decide)
  unfold state rows count
  rw [h2, h 3 (by decide) (by decide) (by decide)]
  congr 2
  funext i
  exact rowAt_same (fun j hj => h j (by omega) (by omega) (by omega)) i

theorem any_eq (l : List Entry) (good : Entry → Bool) : l.any good = (l.findIdx? good).isSome := by
  cases e : l.findIdx? good with
  | none => simpa [List.findIdx?_eq_none_iff] using e
  | some i =>
    obtain ⟨h, t, -⟩ := List.findIdx?_eq_some_iff_getElem.mp e
    exact List.any_eq_true.mpr ⟨_, List.getElem_mem h, t⟩

/-! ## The two loops -/

/-- What a search leaves. -/
structure Searched (m m' : Mem w) (good : Entry → Bool) : Prop where
  /-- Every word but 5 is as it was. -/
  keeps : ∀ j, j ≠ 5 → m'.read j = m.read j
  /-- One round for each row at most. -/
  rounds : m'.rounds ≤ m.rounds + count m
  /-- Nothing was found, or the first good row. -/
  found : (m'.read 5 = 0 ∧ (rows m).findIdx? good = none) ∨
    ∃ i < count m, (m'.read 5).toNat = i + 1 ∧ (rows m).findIdx? good = some i

theorem search_did (fits : count m ≤ room w)
    {good : UInt64 → UInt64 → UInt64 → UInt64 → Bool} {good' : Entry → Bool}
    (g : ∀ h a b n, good h a b n = good' ⟨h, (a, b), n.toNat⟩) :
    Searched m (search m good) good' := by
  have lt := room_lt w
  unfold search
  refine loop_rule (P := fun left x m' => x.toNat + left = count m ∧
      (∀ j, j ≠ 5 → m'.read j = m.read j) ∧ m'.read 5 = 0 ∧
      m'.rounds + left = m.rounds + count m ∧ ∀ i < x.toNat, good' (rowAt m i) = false)
    (Q := fun m' => Searched m m' good') ?_ ?_ ?_
  · rintro left x m' ⟨hx, k, z, r, no⟩
    have c : x < slots w := by rw [slot_lt m]; omega
    have x1 : (x + 1).toNat = x.toNat + 1 := by
      rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; omega
    have e : good (part m'.tick x 0 c) (part m'.tick x 1 c) (part m'.tick x 2 c)
        (part m'.tick x 3 c) = good' (rowAt m x.toNat) := by
      simp only [part_read, Mem.read_tick, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
        Nat.add_zero, g]
      rw [k _ (by omega), k _ (by omega), k _ (by omega), k _ (by omega)]; rfl
    rw [dite_eq_left c, e]
    cases t : good' (rowAt m x.toNat)
    case false =>
      refine ⟨by omega, k, z, by simp only [Mem.rounds_tick]; omega, fun i hi => ?_⟩
      by_cases h : i = x.toNat
      · rw [h, t]
      · exact no i (by omega)
    case true =>
      refine ⟨fun j hj => ?_, by simp only [Mem.rounds_put, Mem.rounds_tick]; omega,
        .inr ⟨x.toNat, by omega, ?_, ?_⟩⟩
      · rw [Mem.read_put]; exact (ite_eq_right hj).trans (k j hj)
      · rw [Mem.read_put]; exact (congrArg UInt64.toNat (ite_eq_left rfl)).trans x1
      · rw [List.findIdx?_eq_some_iff_getElem]
        refine ⟨by simp; omega, by rw [rows_get]; exact t, fun j hj => ?_⟩
        rw [rows_get, no j hj]; simp
  · rintro x m' ⟨hx, k, z, r, no⟩
    refine ⟨k, by omega, .inl ⟨z, ?_⟩⟩
    rw [List.findIdx?_eq_none_iff]
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [rows_get]; exact no i (by simp at hi; omega)
  · refine ⟨by simp [count], fun j hj => ?_, by simp, by simp [count], by simp⟩
    rw [Mem.read_put]; exact ite_eq_right hj

theorem Searched.state {good : Entry → Bool} (s : Searched m m' good) : state m' = state m :=
  state_same fun j _ _ h => s.keeps j h

theorem Searched.count {good : Entry → Bool} (s : Searched m m' good) : count m' = count m := by
  unfold Handles.count; rw [s.keeps 2 (by decide)]

theorem shut_did {i : UInt64} (hi : i.toNat < count m) (fits : count m ≤ room w) :
    (∀ j < 32, (shut i m).read j = m.read j) ∧ (shut i m).rounds ≤ m.rounds + count m ∧
      ∀ j < count m - 1, rowAt (shut i m) j = rowAt m (if j < i.toNat then j else j + 1) := by
  have lt := room_lt w
  unfold shut
  refine loop_rule (P := fun left x m' => x.toNat + left + 1 = count m ∧ i.toNat ≤ x.toNat ∧
      (∀ j < 32, m'.read j = m.read j) ∧ m'.rounds + left ≤ m.rounds + count m ∧
      ∀ j < count m, rowAt m' j =
        rowAt m (if j < i.toNat then j else if j < x.toNat then j + 1 else j))
    (Q := fun m' => (∀ j < 32, m'.read j = m.read j) ∧ m'.rounds ≤ m.rounds + count m ∧
      ∀ j < count m - 1, rowAt m' j = rowAt m (if j < i.toNat then j else j + 1)) ?_ ?_ ?_
  · rintro left x m' ⟨hx, le, k, r, e⟩
    have x1 : (x + 1).toNat = x.toNat + 1 := by
      rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; omega
    have c : x < slots w ∧ x + 1 < slots w := by
      rw [slot_lt m, slot_lt m, x1]; omega
    rw [dite_eq_left c]
    refine ⟨by omega, by omega, fun j hj => (write_low hj).trans (k j hj),
      by simp only [write_rounds, Mem.rounds_tick]; omega, fun j hj => ?_⟩
    rw [rowAt_write]
    by_cases h : j = x.toNat
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega), h]
      have := e (x.toNat + 1) (by omega)
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
      rw [← this]
      simp only [part_read, Mem.read_tick, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
        Nat.add_zero, x1]
      rfl
    · rw [ite_eq_right h]
      refine (rowAt_same (m := m') (fun _ _ => rfl) j).trans ((e j hj).trans ?_)
      congr 1
      split
      · rfl
      · split
        · rw [ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega)]
  · rintro x m' ⟨hx, le, k, r, e⟩
    refine ⟨k, by omega, fun j hj => (e j (by omega)).trans ?_⟩
    congr 1
    split
    · rfl
    · rw [ite_eq_left (by omega)]
  · have e : (word m 2 - i - 1).toNat = count m - i.toNat - 1 := by
      rw [Mem.word_eq]
      unfold count at *
      have := (m.read 2).toNat_lt
      simp only [UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [e]
    refine ⟨by omega, Nat.le_refl _, fun _ _ => rfl, by omega, fun j _ => ?_⟩
    congr 1
    split
    · rfl
    · rfl

/-! ## The calls -/

/-- A call in words. -/
inductive Ask where
  /-- `lean_boot_handles_create`. -/
  | create (a b interface : UInt64)
  /-- `lean_boot_handles_install`. -/
  | install (h a b interface : UInt64)
  /-- `lean_boot_handles_uninstall`. -/
  | uninstall (h a b interface : UInt64)
  /-- `lean_boot_handles_replace`. -/
  | replace (h a b old new : UInt64)
  /-- `lean_boot_handles_find`. -/
  | find (h a b : UInt64)

/-- The linked call. -/
def Ask.run (m : Mem w) : Ask → Mem w
  | .create a b interface => Handles.create w a b interface m
  | .install h a b interface => Handles.install w h a b interface m
  | .uninstall h a b interface => Handles.uninstall w h a b interface m
  | .replace h a b old new => Handles.replace w h a b old new m
  | .find h a b => Handles.find w h a b m

/-- The call that the words name. -/
def Ask.call : Ask → Call UInt64 Id
  | .create a b interface => .create (a, b) interface.toNat
  | .install h a b interface => .install h (a, b) interface.toNat
  | .uninstall h a b interface => .uninstall h (a, b) interface.toNat
  | .replace h a b old new => .replace h (a, b) old.toNat new.toNat
  | .find h a b => .find h (a, b)

/-- How the caller reads the answer: word 1 has what was made or found. -/
noncomputable def Ask.reads (m : Mem w) : Ask → Answer
  | .create .. => answer m (.created (m.read 1))
  | .find .. => answer m (.found (m.read 1).toNat)
  | _ => answer m .done

/-- The most rounds of one call. -/
def callRounds (w : UInt64) : Nat := 2 * room w

/-- What is left after a call that was refused, or that only looked. -/
structure Refused (m m' : Mem w) (rounds : Nat) (a : Answer) : Prop where
  /-- The table is as it was. -/
  state : state m' = state m
  /-- The answer is there, whatever a done call would say. -/
  answer : ∀ good, answer m' good = a
  /-- The rounds are few. -/
  rounds : m'.rounds ≤ rounds

theorem lacks_did (fits : count m ≤ room w) (h : UInt64) :
    Refused m (lacks m h) (m.rounds + count m) ((state m).lacks h) := by
  have s := search_did (m := m) (good := fun h' _ _ _ => h' == h) (good' := (·.handle = h)) fits
    fun h' a b n => by rw [Bool.eq_iff_iff]; simp
  have o : (state m).opened h = ((rows m).findIdx? (·.handle = h)).isSome :=
    any_eq _ _
  unfold lacks
  dsimp only
  refine ⟨?_, fun good => ?_, s.rounds⟩
  · refine (state_same fun j h0 _ _ => ?_).trans s.state
    rw [Mem.read_put]; exact ite_eq_right h0
  · unfold answer State.lacks
    rw [Mem.word_eq, o]
    have five : (5 : UInt64).toNat = 5 := rfl
    rw [five]
    rcases s.found with ⟨z, e⟩ | ⟨i, -, z, e⟩
    · rw [e, z]; simp
    · have : ¬ (search m fun h' _ _ _ => h' == h).read 5 = 0 := fun x => by
        rw [x] at z; simp at z
      rw [e, ite_eq_right this]; simp

/-- What a table holds after one more row. -/
theorem add_did (fits : count m ≤ room w) (h a b n x : UInt64) :
    if room w ≤ count m then Refused m (add m h a b n x) m.rounds .full
    else rows (add m h a b n x) = rows m ++ [⟨h, (a, b), n.toNat⟩] ∧
      (add m h a b n x).read 3 = m.read 3 ∧ (add m h a b n x).read 0 = 0 ∧
      (add m h a b n x).read 1 = x ∧ (add m h a b n x).rounds = m.rounds := by
  have lt := room_lt w
  have two : (word m 2).toNat = count m := by rw [Mem.word_eq]; rfl
  unfold add
  dsimp only
  split
  next c =>
    rw [dite_eq_right (by rw [slot_lt m, two]; omega)]
    refine ⟨state_same fun j h0 _ _ => ?_, fun good => ?_, Nat.le_refl _⟩
    · rw [Mem.read_put]; exact ite_eq_right h0
    · simp [answer]
  next c =>
    have c' : word m 2 < slots w := by rw [slot_lt m, two]; omega
    rw [dite_eq_left c']
    refine ⟨rows_eq ?_ fun i hi => ?_, ?_, by simp, by simp, rfl⟩
    · have : (word m 2 + 1).toNat = count m + 1 := by
        rw [UInt64.toNat_add, two]; simp only [UInt64.toNat_one]; omega
      simp [count] at *; omega
    · refine (rowAt_same (m := write m (word m 2) h a b n c') (fun j hj => ?_) i).trans ?_
      · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [rowAt_write, two]
        simp only [List.length_append, rows_length, List.length_singleton] at hi
        by_cases e : i = count m
        · subst e; simp
        · rw [ite_eq_right e, List.getElem_append_left (by simp; omega), rows_get]
    · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), write_low (by decide)]

/-- What each linked call does, read from the words before and after it. -/
structure Did (m m' : Mem w) (a : Ask) : Prop where
  /-- The state and the answer are the specification's. -/
  right : (state m', a.reads m') = step (room w) (state m) a.call
  /-- The rounds are few. -/
  rounds : m'.rounds ≤ m.rounds + callRounds w

theorem Refused.did {n : Nat} {x : Answer} (r : Refused m m' n x) {a : Ask}
    (h : step (room w) (Handles.state m) a.call = (Handles.state m, x)) (le : n ≤ m.rounds + callRounds w) :
    Did m m' a where
  right := by rw [h, r.state]; cases a <;> simp only [Ask.reads, r.answer]
  rounds := Nat.le_trans r.rounds le

theorem seek_did (fits : count m ≤ room w) (h a b : UInt64) :
    Searched m (seek m h a b) (names h (a, b)) :=
  search_did fits fun h' a' b' n => by
    rw [Bool.eq_iff_iff]; simp [names, and_assoc]

theorem seekRow_did (fits : count m ≤ room w) (h a b n : UInt64) :
    Searched m (seekRow m h a b n) (· = ⟨h, (a, b), n.toNat⟩) :=
  search_did fits fun h' a' b' n' => by
    rw [Bool.eq_iff_iff]; simp [and_assoc, UInt64.toNat_inj]

theorem create_did (fits : count m ≤ room w) (a b n : UInt64) :
    Did m (create w a b n m) (.create a b n) := by
  have ad := add_did fits (word m 3) a b n (word m 3)
  have three : word m 3 = m.read 3 := by rw [Mem.word_eq]; rfl
  have top : word m 3 = 18446744073709551615 ↔ m.read 3 + 1 = 0 := by
    rw [three]; constructor
    · intro e; rw [e]; rfl
    · intro e
      rw [← UInt64.toNat_inj] at e ⊢
      have := (m.read 3).toNat_lt
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at e ⊢
      omega
  have len : (state m).rows.length = count m := rows_length
  unfold create
  dsimp only
  by_cases c : word m 3 = 18446744073709551615
  · rw [ite_eq_left c]
    refine Refused.did (m' := put m 0 4) (n := m.rounds) (x := .full) ⟨state_same fun j h0 _ _ => ?_,
      fun good => ?_, Nat.le_refl _⟩ ?_ (Nat.le_add_right _ _)
    · rw [Mem.read_put]; exact ite_eq_right h0
    · simp [answer]
    · simp only [Ask.call, step]
      rw [ite_eq_left (.inl (top.mp c))]
  · rw [ite_eq_right c]
    split at ad
    next f =>
      have z : word (add m (word m 3) a b n (word m 3)) 0 ≠ 0 := by
        rw [Mem.word_eq]
        intro z
        have := ad.answer .done
        rw [answer, ite_eq_left (by simpa using z)] at this
        cases this
      rw [ite_eq_right z]
      refine ad.did ?_ (Nat.le_add_right _ _)
      simp only [Ask.call, step]
      rw [ite_eq_left (.inr (by rw [len]; exact f))]
    next f =>
      obtain ⟨r, -, z, o, k⟩ := ad
      rw [ite_eq_left (by rw [Mem.word_eq]; exact z)]
      refine ⟨?_, by rw [Mem.rounds_put, k]; exact Nat.le_add_right _ _⟩
      simp only [Ask.call, step]
      rw [ite_eq_right (by rw [len, not_or]; exact ⟨fun x => c (top.mpr x), f⟩)]
      have r' : rows (put (add m (word m 3) a b n (word m 3)) 3 (word m 3 + 1)) =
          rows (add m (word m 3) a b n (word m 3)) := by
        unfold rows count
        rw [Mem.read_put, ite_eq_right (by decide)]
        congr 1; funext i
        exact rowAt_same (fun j hj => by
          rw [Mem.read_put]
          exact ite_eq_right (by simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)) i
      simp only [state, r', r, Ask.reads, answer]
      generalize add m (word m 3) a b n (word m 3) = m' at z o
      simp [z, o]

theorem install_did (fits : count m ≤ room w) (h a b n : UInt64) :
    Did m (install w h a b n m) (.install h a b n) := by
  have s := seek_did fits h a b
  have fits' : count (seek m h a b) ≤ room w := by rw [s.count]; exact fits
  have l := lacks_did fits' h
  have sr := s.rounds
  have lr := l.rounds
  rw [s.count] at lr
  have few : m.rounds + count m + count m ≤ m.rounds + callRounds w := by unfold callRounds; omega
  have any_ : (state m).rows.any (names h (a, b)) =
      ((rows m).findIdx? (names h (a, b))).isSome := any_eq _ _
  unfold install
  dsimp only
  rw [Mem.word_eq, show (5 : UInt64).toNat = 5 from rfl]
  rcases s.found with ⟨z, e⟩ | ⟨i, -, z, e⟩
  · rw [ite_eq_left z]
    rw [e] at any_
    by_cases o : (state m).opened h
    · have two : (lacks (seek m h a b) h).read 0 = 2 := by
        have := l.answer .done
        rw [s.state, State.lacks, ite_eq_left o] at this
        unfold answer at this
        split at this
        · cases this
        split at this
        · cases this
        split at this
        · assumption
        split at this <;> cases this
      rw [ite_eq_left (by rw [Mem.word_eq]; exact two)]
      have st : state (lacks (seek m h a b) h) = state m := l.state.trans s.state
      have len : count (lacks (seek m h a b) h) = count m := by
        have := congrArg (·.rows.length) st
        simpa [state] using this
      have ad := add_did (m := lacks (seek m h a b) h) (by rw [len]; exact fits) h a b n 0
      rw [len] at ad
      split at ad
      next f =>
        refine Refused.did ⟨ad.state.trans st, ad.answer, ad.rounds⟩ ?_ (by omega)
        simp only [Ask.call, step, any_, o]
        rw [ite_eq_right (by simp), ite_eq_right (by simp),
          ite_eq_left (by rw [show (state m).rows.length = count m from rows_length]; exact f)]
      next f =>
        obtain ⟨r, t, z, -, k⟩ := ad
        refine ⟨?_, by omega⟩
        simp only [Ask.call, step, any_, o]
        rw [ite_eq_right (by simp), ite_eq_right (by simp),
          ite_eq_right (by rw [show (state m).rows.length = count m from rows_length]; exact f)]
        have r1 : rows (lacks (seek m h a b) h) = rows m := congrArg State.rows st
        have r2 : (lacks (seek m h a b) h).read 3 = m.read 3 := congrArg State.next st
        simp only [state, r, t, r1, r2, Ask.reads, answer, z, ite_true]
    · have one : (lacks (seek m h a b) h).read 0 ≠ 2 := by
        intro x
        have := l.answer .done
        rw [s.state, State.lacks, ite_eq_right o] at this
        simp [answer, x] at this
      rw [ite_eq_right (by rw [Mem.word_eq]; exact one)]
      refine Refused.did ⟨l.state.trans s.state, l.answer, l.rounds⟩ ?_ (by rw [s.count]; omega)
      simp only [Ask.call, step, any_, s.state, State.lacks, o]
      simp
  · rw [ite_eq_right fun x => by rw [x] at z; simp at z]
    rw [e] at any_
    refine Refused.did (m' := put (seek m h a b) 0 3) (n := m.rounds + count m) (x := .taken)
      ⟨(state_same fun j h0 _ _ => ?_).trans s.state, fun good => ?_, s.rounds⟩ ?_ (by omega)
    · rw [Mem.read_put]; exact ite_eq_right h0
    · simp [answer]
    · simp only [Ask.call, step, any_]; simp

/-- The end of a call that did not find what it needs. -/
theorem lacks_after {good : Entry → Bool} (fits : count m ≤ room w) (s : Searched m m' good)
    {h : UInt64} {a : Ask}
    (e : step (room w) (state m) a.call = (state m, (state m).lacks h)) :
    Did m (lacks m' h) a := by
  have l := lacks_did (m := m') (by rw [s.count]; exact fits) h
  have r := s.rounds
  have r' := l.rounds
  rw [s.count] at r'
  refine Refused.did (n := (lacks m' h).rounds) ⟨l.state.trans s.state, l.answer, Nat.le_refl _⟩ ?_
    (by unfold callRounds; omega)
  rw [e, s.state]

/-- A found place, as the number of a slot. -/
theorem found_slot {x : UInt64} {i : Nat} (h : x.toNat = i + 1) (lt : i < room w) (m : Mem w) :
    x - 1 < slots w ∧ (x - 1).toNat = i := by
  have := x.toNat_lt
  have e : (x - 1).toNat = i := by
    simp only [UInt64.toNat_sub, UInt64.toNat_one]; omega
  exact ⟨by rw [slot_lt m, e]; exact lt, e⟩

/-- Nothing found is no slot. -/
theorem lost_slot {x : UInt64} (h : x = 0) (m : Mem w) : ¬ x - 1 < slots w := by
  have := room_lt w
  subst h
  rw [slot_lt m]
  have : ((0 : UInt64) - 1).toNat = 18446744073709551615 := by decide
  omega

theorem uninstall_did (fits : count m ≤ room w) (h a b n : UInt64) :
    Did m (uninstall w h a b n m) (.uninstall h a b n) := by
  have s := seekRow_did fits h a b n
  have sr := s.rounds
  unfold uninstall
  dsimp only
  rw [Mem.word_eq, show (5 : UInt64).toNat = 5 from rfl]
  rcases s.found with ⟨z, e⟩ | ⟨i, hi, z, e⟩
  · rw [ite_eq_left z]
    refine lacks_after fits s ?_
    simp only [Ask.call, step, show (state m).rows = rows m from rfl, e]
  · rw [ite_eq_right fun x => by rw [x] at z; simp at z]
    obtain ⟨-, x⟩ := found_slot z (by omega : i < room w) m
    generalize (seekRow m h a b n).read 5 - 1 = x' at x
    obtain ⟨k, r, sh⟩ := shut_did (m := seekRow m h a b n) (i := x')
      (by rw [x, s.count]; exact hi) (by rw [s.count]; exact fits)
    rw [s.count] at r sh
    refine ⟨?_, by simp only [Mem.rounds_put]; unfold callRounds; omega⟩
    simp only [Ask.call, step, show (state m).rows = rows m from rfl, e, Ask.reads]
    generalize shut x' (seekRow m h a b n) = m2 at k sh r
    have two : (word m2 2).toNat = count m := by
      rw [Mem.word_eq]
      exact (congrArg UInt64.toNat (k 2 (by decide))).trans s.count
    have c' : (word m2 2 - 1).toNat = count m - 1 := by
      have := (word m2 2).toNat_lt
      simp only [UInt64.toNat_sub, UInt64.toNat_one]; omega
    have three : m2.read 3 = m.read 3 := (k 3 (by decide)).trans (s.keeps 3 (by decide))
    have r' : rows (put (put m2 2 (word m2 2 - 1)) 0 0) = (rows m).eraseIdx i := by
      have len : ((rows m).eraseIdx i).length = count m - 1 := by
        rw [List.length_eraseIdx, rows_length, ite_eq_left hi]
      refine rows_eq (by rw [len, ← c']; simp [count]) fun j hj => ?_
      rw [len] at hj
      refine (rowAt_same (m := m2) (fun l hl => ?_) j).trans ((sh j hj).trans ?_)
      · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [rowAt_same (m := m) (fun l hl => s.keeps l (by omega)), List.getElem_eraseIdx, x]
        split <;> rw [rows_get]
    unfold state
    rw [r']
    simp [answer, three]

theorem replace_did (fits : count m ≤ room w) (h a b old new : UInt64) :
    Did m (replace w h a b old new m) (.replace h a b old new) := by
  have s := seekRow_did fits h a b old
  have sr := s.rounds
  unfold replace
  dsimp only
  have five : word (seekRow m h a b old) 5 = (seekRow m h a b old).read 5 := Mem.word_eq ..
  rcases s.found with ⟨z, e⟩ | ⟨i, hi, z, e⟩
  · rw [dite_eq_right (lost_slot (five.trans z) m)]
    refine lacks_after fits s ?_
    simp only [Ask.call, step, show (state m).rows = rows m from rfl, e]
  · obtain ⟨c, x⟩ := found_slot (five ▸ z) (by omega : i < room w) m
    rw [dite_eq_left c]
    refine ⟨?_, by simp only [Mem.rounds_put, write_rounds]; unfold callRounds; omega⟩
    simp only [Ask.call, step, show (state m).rows = rows m from rfl, e, Ask.reads]
    have r' : rows (put (write (seekRow m h a b old) (word (seekRow m h a b old) 5 - 1)
        h a b new c) 0 0) = (rows m).set i ⟨h, (a, b), new.toNat⟩ := by
      refine rows_eq ?_ fun j hj => ?_
      · rw [List.length_set, rows_length, ← s.count]
        simp [count, write_low]
      · refine (rowAt_same (m := write (seekRow m h a b old) _ h a b new c) (fun l hl => ?_)
          j).trans ?_
        · rw [Mem.read_put]
          exact ite_eq_right (by simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
        · rw [rowAt_write, x, List.getElem_set, rows_get,
            rowAt_same (m := m) (fun l hl => s.keeps l (by omega))]
          simp only [eq_comm]
    unfold state
    rw [r']
    simp [answer, write_low, s.keeps]

theorem find_did (fits : count m ≤ room w) (h a b : UInt64) :
    Did m (find w h a b m) (.find h a b) := by
  have s := seek_did fits h a b
  have sr := s.rounds
  unfold find
  dsimp only
  have five : word (seek m h a b) 5 = (seek m h a b).read 5 := Mem.word_eq ..
  rcases s.found with ⟨z, e⟩ | ⟨i, hi, z, e⟩
  · rw [dite_eq_right (lost_slot (five.trans z) m)]
    refine lacks_after fits s ?_
    have : (rows m).find? (names h (a, b)) = none := by
      rw [List.findIdx?_eq_none_iff] at e
      rw [List.find?_eq_none]; intro x hx; rw [e x hx]; simp
    simp only [Ask.call, step, show (state m).rows = rows m from rfl, this]
  · obtain ⟨c, x⟩ := found_slot (five ▸ z) (by omega : i < room w) m
    rw [dite_eq_left c]
    refine ⟨?_, by simp only [Mem.rounds_put]; unfold callRounds; omega⟩
    have : (rows m).find? (names h (a, b)) = some (rowAt m i) := by
      obtain ⟨l, t, no⟩ := List.findIdx?_eq_some_iff_getElem.mp e
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by rw [← rows_get l]; exact t, i, l, rows_get l, fun j hj => ?_⟩
      have := no j hj
      simpa using this
    have st : state (put (put (seek m h a b) 0 0) 1 (part (seek m h a b)
        (word (seek m h a b) 5 - 1) 3 c)) = state m := by
      refine (state_same fun j h0 h1 _ => ?_).trans s.state
      rw [Mem.read_put]
      refine (ite_eq_right h1).trans ?_
      rw [Mem.read_put]; exact ite_eq_right h0
    simp only [Ask.call, step, show (state m).rows = rows m from rfl, this, st, Ask.reads]
    congr 1
    unfold answer
    rw [ite_eq_left (by simp)]
    congr 1
    simp only [Mem.read_put, part_read, x]
    exact congrArg UInt64.toNat (s.keeps _ (by omega))

theorem Ask.did (fits : count m ≤ room w) (a : Ask) : Did m (a.run m) a := by
  cases a with
  | create a b n => exact create_did fits a b n
  | install h a b n => exact install_did fits h a b n
  | uninstall h a b n => exact uninstall_did fits h a b n
  | replace h a b old new => exact replace_did fits h a b old new
  | find h a b => exact find_did fits h a b

theorem Ask.fits (a : Ask) : Fits a.call := by
  cases a <;> simp only [Ask.call, Fits, UInt64.toNat_lt, and_self]

theorem Ask.good (g : Good (room w) (state m)) (a : Ask) : Good (room w) (state (a.run m)) := by
  have fits : count m ≤ room w := by simpa [state] using g.fits
  have := congrArg Prod.fst (a.did fits).right
  rw [show state (a.run m) = _ from this]
  exact step_good g _ a.fits

/-! ## Beside the specification -/

/-- How much memory the firmware keeps for the table. -/
structure Sizes where
  /-- In words. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat

/-- The words before anything was done. -/
def Sizes.mem (c : Sizes) (earlier : Nat → UInt64) : Mem c.words :=
  ⟨Array.ofFn fun i : Fin c.words.toNat => earlier i, by simp, c.enough, 0⟩

/-- What was done with the words so far. -/
structure Life where
  /-- What they held before. -/
  earlier : Nat → UInt64
  /-- The calls since the table was started. -/
  asked : List Ask

/-- The words after all the calls. -/
def Life.now (l : Life) (c : Sizes) : Mem c.words :=
  l.asked.foldl Ask.run (start c.words (c.mem l.earlier))

/-- The state that they should lead to. -/
def Life.leads (l : Life) (room : Nat) : State :=
  l.asked.foldl (fun s a => (step room s a.call).1) Spec.Handles.fresh

theorem start_did (m : Mem w) : state (start w m) = Spec.Handles.fresh ∧
    (start w m).rounds = m.rounds := by
  refine ⟨?_, rfl⟩
  simp [state, rows, count, start, Spec.Handles.fresh]

theorem asked_right (l : List Ask) : ∀ {m : Mem w} {s : State}, Good (room w) s → state m = s →
    Good (room w) (l.foldl (fun s a => (step (room w) s a.call).1) s) ∧
      state (l.foldl Ask.run m) = l.foldl (fun s a => (step (room w) s a.call).1) s := by
  induction l with
  | nil => exact fun g h => ⟨g, h⟩
  | cons a l ih =>
    rintro m s g rfl
    have fits : count m ≤ room w := by simpa [state] using g.fits
    exact ih (step_good g _ a.fits) (congrArg Prod.fst (a.did fits).right)

theorem Life.right (l : Life) (c : Sizes) :
    Good (room c.words) (l.leads (room c.words)) ∧ state (l.now c) = l.leads (room c.words) :=
  asked_right _ (fresh_good _) (start_did _).1

theorem Life.fits (l : Life) (c : Sizes) : count (l.now c) ≤ room c.words := by
  have := (l.right c).2 ▸ (l.right c).1.fits
  simpa [state] using this

/-- The five linked calls that use the table: one more of them after a whole life. -/
noncomputable def caller : LeanBoot.Core Sizes (Life × Ask) (State × Answer) where
  specification c x := step (room c.words) (x.1.leads (room c.words)) x.2.call
  running c x := (state (x.2.run (x.1.now c)), x.2.reads (x.2.run (x.1.now c)))
  rounds c x := (x.2.run (x.1.now c)).rounds - (x.1.now c).rounds
  budget c := callRounds c.words

/-- The linked call `lean_boot_handles_start`. It has no loop. -/
noncomputable def starter : LeanBoot.Core Sizes (Nat → UInt64) State where
  specification _ _ := Spec.Handles.fresh
  running c earlier := state (start c.words (c.mem earlier))
  rounds c earlier := (start c.words (c.mem earlier)).rounds
  budget _ := 0

theorem caller_kept : caller.Promise where
  equal c x := by
    have := (x.2.did (x.1.fits c)).right
    rw [(x.1.right c).2] at this
    exact this
  bounded c x := by
    have := (x.2.did (x.1.fits c)).rounds
    simp only [caller]; omega

theorem starter_kept : starter.Promise where
  equal _ _ := (start_did _).1
  bounded _ _ := Nat.le_of_eq (start_did _).2

/-! ## The core as a machine -/

/-- Words that hold a state. -/
def Sizes.hold (c : Sizes) (s : State) : Mem c.words :=
  c.mem fun j =>
    if j = 2 then UInt64.ofNat s.rows.length
    else if j = 3 then s.next
    else match s.rows[(j - 32) / 4]? with
      | some r => if (j - 32) % 4 = 0 then r.handle else if (j - 32) % 4 = 1 then r.id.1
        else if (j - 32) % 4 = 2 then r.id.2 else UInt64.ofNat r.interface
      | none => 0

theorem hold_state (c : Sizes) {s : State} (g : Good (room c.words) s) : state (c.hold s) = s := by
  have fits := g.fits
  have enough := c.enough
  have lt := c.words.toNat_lt
  unfold room at fits
  have at_ : ∀ j, j < c.words.toNat → (c.hold s).read j =
      if j = 2 then UInt64.ofNat s.rows.length
      else if j = 3 then s.next
      else match s.rows[(j - 32) / 4]? with
        | some r => if (j - 32) % 4 = 0 then r.handle else if (j - 32) % 4 = 1 then r.id.1
          else if (j - 32) % 4 = 2 then r.id.2 else UInt64.ofNat r.interface
        | none => 0 := by
    intro j hj
    simp only [Sizes.hold, Sizes.mem, Mem.read, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      dite_eq_left hj, Option.getD_some]
  have r : rows (c.hold s) = s.rows := by
    refine rows_eq ?_ fun i hi => ?_
    · unfold count
      rw [at_ 2 (by omega), ite_eq_left rfl, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    · have e : ∀ k < 4, (c.hold s).read (32 + 4 * i + k) =
          if k = 0 then s.rows[i].handle else if k = 1 then s.rows[i].id.1
          else if k = 2 then s.rows[i].id.2 else UInt64.ofNat s.rows[i].interface := by
        intro k hk
        rw [at_ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          show (32 + 4 * i + k - 32) / 4 = i by omega,
          show (32 + 4 * i + k - 32) % 4 = k by omega, List.getElem?_eq_getElem hi]
      have n := (g.given _ (List.getElem_mem hi)).2.2
      have e0 := e 0 (by decide)
      have e1 := e 1 (by decide)
      have e2 := e 2 (by decide)
      have e3 := e 3 (by decide)
      simp only [Nat.add_zero, ite_true, Nat.reduceEqDiff, ite_false] at e0 e1 e2 e3
      unfold rowAt
      rw [e0, e1, e2, e3, UInt64.toNat_ofNat', Nat.mod_eq_of_lt n]
  unfold state
  rw [r, at_ 3 (by omega), ite_eq_right (by decide), ite_eq_left rfl]

/-- A call in words. -/
def words : Call UInt64 Id → Ask
  | .create id n => .create id.1 id.2 (UInt64.ofNat n)
  | .install h id n => .install h id.1 id.2 (UInt64.ofNat n)
  | .uninstall h id n => .uninstall h id.1 id.2 (UInt64.ofNat n)
  | .replace h id old new => .replace h id.1 id.2 (UInt64.ofNat old) (UInt64.ofNat new)
  | .find h id => .find h id.1 id.2

theorem words_call {call : Call UInt64 Id} (h : Fits call) : (words call).call = call := by
  have e : ∀ n : Nat, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n h => by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h
  cases call with
  | replace => simp only [words, Ask.call, e _ h.1, e _ h.2]
  | find => rfl
  | _ => simp only [words, Ask.call, e _ h]

/-- The table that runs. It starts with the linked call, and each step is a linked call on
words that hold the state. No program can pass an interface of more than 64 bits, so there is
nothing to run for a call that has one. -/
noncomputable def table (c : Sizes) : Machine UInt64 Id where
  State := State
  start s := ∃ earlier, s = state (start c.words (c.mem earlier))
  step s call :=
    if Fits call then
      (state ((words call).run (c.hold s)), ((words call).reads ((words call).run (c.hold s))).reply)
    else s.misfit call
  rows := State.rows
  closed s h := h ≠ 0 ∧ h < s.next ∧ s.opened h = false
  capacity := room c.words

theorem table_step (c : Sizes) {s : State} (g : Good (room c.words) s) (call : Call UInt64 Id) :
    (table c).step s call = (model (room c.words)).step s call := by
  by_cases f : Fits call
  · have fits : count (c.hold s) ≤ room c.words := by
      have := g.fits
      rw [← hold_state c g] at this
      simpa [state] using this
    have := ((words call).did fits).right
    rw [hold_state c g, words_call f] at this
    refine (ite_eq_left f).trans (Eq.trans ?_ (ite_eq_left f).symm)
    rw [← this]
  · exact (ite_eq_right f).trans (ite_eq_right f).symm

theorem table_reach (c : Sizes) {s : State} (h : Reachable (table c).start (table c).step s) :
    Reachable (model (room c.words)).start (model (room c.words)).step s := by
  induction h with
  | start e =>
    obtain ⟨earlier, rfl⟩ := e
    exact .start (start_did _).1
  | step call _ ih =>
    rw [table_step c (reach_good ih)]
    exact .step call ih

theorem table_kept (c : Sizes) : LeanBoot.Handles.Promise (table c) := by
  have k := model_kept (room c.words)
  have eq : ∀ {s}, Reachable (table c).start (table c).step s → ∀ call,
      (table c).step s call = (model (room c.words)).step s call :=
    fun h => table_step c (reach_good (table_reach c h))
  exact {
    unknown_refused := fun s call h r => by
      rw [eq r]; exact k.unknown_refused s call h (table_reach c r)
    changes_right := fun s call r => by
      rw [eq r]; exact k.changes_right s call (table_reach c r)
    closed_for_good := fun s call h r => by
      rw [eq r]; exact k.closed_for_good s call h (table_reach c r)
    closes := fun s call h r => by
      rw [eq r]; exact k.closes s call h (table_reach c r)
    created_new := fun s call h r => by
      rw [eq r]; exact k.created_new s call h (table_reach c r)
    well_formed := fun s r => k.well_formed s (table_reach c r)
    finds_right := fun s h id n r => by
      rw [eq r]; exact k.finds_right s h id n (table_reach c r) }

/-- The size that the firmware uses. -/
def Sizes.firmware : Sizes := ⟨UInt64.ofNat (32 + 4 * entries), by decide⟩

end LeanBoot.Core.Handles

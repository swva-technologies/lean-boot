-- SPDX-License-Identifier: MIT
import LeanBoot.Handles.Refinement

/-!
# Handles and protocols: the specification keeps the promises

Nothing in this part is about the running code.
-/

namespace LeanBoot.Spec.Handles

open LeanBoot.Handles

variable {room : Nat} {s : State}

instance (call : Call UInt64 Id) : Decidable (Fits call) := by
  cases call <;> unfold Fits <;> infer_instance

/-- What is answered to a call that nobody can make. -/
def State.misfit (s : State) (call : Call UInt64 Id) : State × Reply UInt64 :=
  (s, match call.names with
    | some h => if s.opened h then .refused else .invalidParameter
    | none => .refused)

/-- The specification as a machine. -/
def model (room : Nat) : Machine UInt64 Id where
  State := State
  start s := s = fresh
  step s call :=
    if Fits call then ((step room s call).1, (step room s call).2.reply) else s.misfit call
  rows := State.rows
  closed s h := h ≠ 0 ∧ h < s.next ∧ s.opened h = false
  capacity := room

theorem lacks_unknown {h : UInt64} (o : s.opened h = false) : s.lacks h = .unknown := by
  simp [State.lacks, o]

/-- A list is one of its elements and the others, in some order. -/
theorem perm_erase {α : Type} : ∀ {l : List α} {i : Nat} (h : i < l.length),
    l.Perm (l[i] :: l.eraseIdx i)
  | _ :: _, 0, _ => .refl _
  | a :: l, i + 1, h => ((perm_erase (l := l) (by simpa using h)).cons a).trans (.swap _ _ _)

/-- The same after that element was changed. -/
theorem perm_set {α : Type} : ∀ {l : List α} {i : Nat} (_ : i < l.length) (b : α),
    (l.set i b).Perm (b :: l.eraseIdx i)
  | _ :: _, 0, _, _ => .refl _
  | a :: l, i + 1, h, b => ((perm_set (l := l) (by simpa using h) b).cons a).trans (.swap _ _ _)

/-- What a call does to the rows and the counter. -/
theorem step_changes (room : Nat) (s : State) (call : Call UInt64 Id) :
    Changes s.rows (step room s call).1.rows call (step room s call).2.reply ∧
    ((step room s call).1.next = s.next ∧ (∀ h, (step room s call).2.reply ≠ .created h) ∧
        (∀ r ∈ (step room s call).1.rows, ∃ r' ∈ s.rows, r'.handle = r.handle) ∨
      s.next + 1 ≠ 0 ∧ (step room s call).1.next = s.next + 1 ∧
        (step room s call).2 = .created s.next ∧
        ∃ id n, call = .create id n ∧ (step room s call).1.rows = s.rows ++ [⟨s.next, id, n⟩]) := by
  have same : ∀ l : List Entry, ∀ r ∈ l, ∃ r' ∈ l, r'.handle = r.handle := fun _ r h => ⟨r, h, rfl⟩
  have lacks : ∀ h, Changes s.rows s.rows call (s.lacks h).reply := fun h => by
    unfold State.lacks; cases call <;> split <;> rfl
  have not_made : ∀ h h', (s.lacks h).reply ≠ .created h' := fun h h' => by
    unfold State.lacks; split <;> nofun
  cases call with
  | create id n =>
    simp only [step]
    split
    next => exact ⟨rfl, .inl ⟨rfl, nofun, same _⟩⟩
    next c =>
      rw [not_or] at c
      exact ⟨List.perm_append_singleton _ _, .inr ⟨c.1, rfl, rfl, id, n, rfl, rfl⟩⟩
  | install h id n =>
    simp only [step]
    split
    next => exact ⟨rfl, .inl ⟨rfl, nofun, same _⟩⟩
    next =>
      split
      next => exact ⟨rfl, .inl ⟨rfl, nofun, same _⟩⟩
      next o =>
        split
        next => exact ⟨rfl, .inl ⟨rfl, nofun, same _⟩⟩
        next =>
          refine ⟨List.perm_append_singleton _ _, .inl ⟨rfl, nofun, fun r hr => ?_⟩⟩
          rcases List.mem_append.mp hr with hr | hr
          · exact ⟨r, hr, rfl⟩
          · cases List.mem_singleton.mp hr
            exact opened_iff.mp (by simpa using o)
  | uninstall h id n =>
    simp only [step]
    split
    next i e =>
      obtain ⟨l, t, -⟩ := List.findIdx?_eq_some_iff_getElem.mp e
      refine ⟨?_, .inl ⟨rfl, nofun, fun r hr => ⟨r, List.mem_of_mem_eraseIdx hr, rfl⟩⟩⟩
      have := perm_erase l
      rwa [show s.rows[i] = _ from by simpa using t] at this
    next => exact ⟨lacks h, .inl ⟨rfl, not_made h, same _⟩⟩
  | replace h id old new =>
    simp only [step]
    split
    next i e =>
      obtain ⟨l, t, -⟩ := List.findIdx?_eq_some_iff_getElem.mp e
      have t : s.rows[i] = ⟨h, id, old⟩ := by simpa using t
      refine ⟨⟨s.rows.eraseIdx i, ?_, perm_set l _⟩, .inl ⟨rfl, nofun, fun r hr => ?_⟩⟩
      · have := perm_erase l
        rwa [t] at this
      · rcases List.mem_or_eq_of_mem_set hr with hr | rfl
        · exact ⟨r, hr, rfl⟩
        · exact ⟨_, List.getElem_mem l, by rw [t]⟩
    next => exact ⟨lacks h, .inl ⟨rfl, not_made h, same _⟩⟩
  | find h id =>
    simp only [step]
    split
    next => exact ⟨rfl, .inl ⟨rfl, nofun, same _⟩⟩
    next => exact ⟨lacks h, .inl ⟨rfl, not_made h, same _⟩⟩

theorem model_step (call : Call UInt64 Id) : ((model room).step s call).1 = s ∨
    Fits call ∧ (model room).step s call = ((step room s call).1, (step room s call).2.reply) := by
  show (ite _ _ _ : State × Reply UInt64).1 = s ∨ _ ∧ ite _ _ _ = _
  by_cases f : Fits call
  · exact .inr ⟨f, ite_eq_left f⟩
  · exact .inl (congrArg Prod.fst (ite_eq_right f))

theorem reach_good (h : Reachable (model room).start (model room).step s) : Good room s := by
  induction h with
  | start e => rw [show _ = fresh from e]; exact fresh_good room
  | step c _ ih =>
    rcases model_step (room := room) c with e | ⟨f, e⟩
    · rw [e]; exact ih
    · rw [e]; exact step_good ih c f

/-- A handle that is open afterwards was open before, or is the one that was made. -/
theorem opened_step (call : Call UInt64 Id) {h : UInt64}
    (o : ((model room).step s call).1.opened h = true) : s.opened h = true ∨
      h = s.next ∧ s.next + 1 ≠ 0 := by
  rcases model_step (room := room) (s := s) call with e | ⟨-, e⟩
  · rw [e] at o; exact .inl o
  · rw [e] at o
    obtain ⟨r, hr, rfl⟩ := opened_iff.mp o
    rcases (step_changes room s call).2 with ⟨-, -, x⟩ | ⟨ne, -, -, id, n, -, x⟩
    · exact .inl (opened_iff.mpr (x r hr))
    · simp only [x] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact .inl (opened_iff.mpr ⟨r, hr, rfl⟩)
      · cases List.mem_singleton.mp hr
        exact .inr ⟨rfl, ne⟩

theorem next_step (call : Call UInt64 Id) {h : UInt64} (lt : h < s.next) :
    h < ((model room).step s call).1.next := by
  rcases model_step (room := room) (s := s) call with e | ⟨-, e⟩
  · rw [e]; exact lt
  · rw [e]
    rcases (step_changes room s call).2 with ⟨x, -, -⟩ | ⟨ne, x, -⟩
    · simp only [x]; exact lt
    · simp only [x]; exact UInt64.lt_trans lt (next_lt ne)

theorem model_kept (room : Nat) : Promise (model room) where
  unknown_refused s call h _ hn ho := by
    have o : s.opened h = false := by
      rw [Bool.eq_false_iff]; exact fun x => ho (opened_iff.mp x)
    by_cases fits : Fits call
    · refine (ite_eq_left fits).trans ?_
      have none_ : ∀ good : Entry → Bool, (∀ r, good r = true → r.handle = h) →
          s.rows.any good = false := fun good e => by
        rw [Bool.eq_false_iff]; intro x
        obtain ⟨r, hr, t⟩ := List.any_eq_true.mp x
        exact ho ⟨r, hr, e r t⟩
      cases call with
      | create => cases hn
      | install h' id n =>
        cases hn
        simp only [step, none_ (names h id) (by simp [names]; intros; assumption), o]
        rfl
      | uninstall h' id n =>
        cases hn
        have : s.rows.findIdx? (· = ⟨h, id, n⟩) = none := by
          rw [List.findIdx?_eq_none_iff]; intro r hr
          rw [decide_eq_false_iff_not]; rintro rfl; exact ho ⟨_, hr, rfl⟩
        simp only [step, this, lacks_unknown o]; rfl
      | replace h' id old new =>
        cases hn
        have : s.rows.findIdx? (· = ⟨h, id, old⟩) = none := by
          rw [List.findIdx?_eq_none_iff]; intro r hr
          rw [decide_eq_false_iff_not]; rintro rfl; exact ho ⟨_, hr, rfl⟩
        simp only [step, this, lacks_unknown o]; rfl
      | find h' id =>
        cases hn
        have : s.rows.find? (names h id) = none := by
          rw [List.find?_eq_none]; intro r hr x
          exact ho ⟨r, hr, by simp [names] at x; exact x.1⟩
        simp only [step, this, lacks_unknown o]; rfl
    · exact (ite_eq_right fits).trans (by simp [State.misfit, hn, o]; rfl)
  changes_right s call _ := by
    by_cases fits : Fits call
    · rw [show (model room).step s call = _ from ite_eq_left fits]
      exact (step_changes room s call).1
    · rw [show (model room).step s call = _ from ite_eq_right fits]
      unfold State.misfit
      cases call <;> simp only [Call.names] <;> (try split) <;> rfl
  closed_for_good s call h _ := by
    rintro ⟨h0, lt, o⟩
    refine ⟨fun x => ?_, h0, next_step call lt, ?_⟩
    · rw [opened_iff.mpr x] at o; cases o
    · rw [Bool.eq_false_iff]; intro x
      rcases opened_step call x with y | ⟨rfl, -⟩
      · rw [y] at o; cases o
      · exact UInt64.lt_irrefl _ lt
  closes s call h r ho hn := by
    obtain ⟨x, hx, rfl⟩ := ho
    have := (reach_good r).given x hx
    refine ⟨this.1, next_step call this.2.1, ?_⟩
    rw [Bool.eq_false_iff]; exact fun y => hn (opened_iff.mp y)
  created_new s call h r e := by
    have g := reach_good r
    by_cases f : Fits call
    · have x : (model room).step s call = _ := ite_eq_left f
      rw [x] at e ⊢
      rcases (step_changes room s call).2 with ⟨-, no, -⟩ | ⟨ne, -, y, id, n, rfl, z⟩
      · exact absurd e (no h)
      · simp only [y, Answer.reply, Reply.created.injEq] at e
        subst e
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨r, hr, e⟩
          have := (g.given r hr).2.1
          rw [e] at this; exact UInt64.lt_irrefl _ this
        · rintro ⟨-, lt, -⟩; exact UInt64.lt_irrefl _ lt
        · refine ⟨⟨s.next, id, n⟩, ?_, rfl⟩
          show _ ∈ (step room s _).1.rows
          rw [z]; simp
    · have x : (model room).step s call = _ := ite_eq_right f
      rw [x] at e
      unfold State.misfit at e
      dsimp only at e
      repeat' split at e
      all_goals cases e
  well_formed s r := ⟨(reach_good r).once, (reach_good r).fits⟩
  finds_right s h id n _ e := by
    have e : (step room s (.find h id)).2.reply = .found n := by
      have : (model room).step s (Call.find h id) =
          ((step room s (.find h id)).1, (step room s (.find h id)).2.reply) :=
        ite_eq_left (e := s.misfit (.find h id)) (show Fits (.find h id) from trivial)
      rw [this] at e; exact e
    simp only [step] at e
    split at e
    next r hr =>
      simp only [Answer.reply, Reply.found.injEq] at e
      have t := List.find?_some hr
      have m := List.mem_of_find?_eq_some hr
      simp only [names, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at t
      obtain ⟨a, b, c⟩ := r
      simp only at t e
      rw [← t.1, ← t.2, ← e]; exact m
    next =>
      unfold State.lacks at e
      split at e <;> cases e

end LeanBoot.Spec.Handles

/-!
# Handles and protocols: the core that runs keeps the promises

The table as a machine, for the promises of `LeanBoot.Handles.Promise`.
-/

namespace LeanBoot.Core.Handles

open LeanBoot.Handles LeanBoot.Spec.Handles
open Mem (word put)
open Rows

variable {w : UInt64} {m m' : Mem w}

/-! ## The calls -/

theorem Ask.good (g : Good (room w) (state m)) (a : Ask) : Good (room w) (state (a.run m)) := by
  have fits : count m ≤ room w := by simpa [state] using g.fits
  have := congrArg Prod.fst (a.did fits).right
  rw [show state (a.run m) = _ from this]
  exact step_good g _ a.fits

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
    simp only [Sizes.hold, Sizes.mem, Mem.read, Mem.words_holding, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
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

-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Handles

/-!
# Handles and protocols: the specification keeps the promises

Nothing here is about the running code.
-/

namespace LeanBoot.Spec.Handles

open LeanBoot.Handles

variable {room : Nat} {s : State}

/-- What every state that calls lead to has. -/
structure Good (room : Nat) (s : State) : Prop where
  /-- The rows fit. -/
  fits : s.rows.length ≤ room
  /-- No handle has the same protocol twice. -/
  once : (s.rows.map fun r => (r.handle, r.id)).Nodup
  /-- Each handle was given, and an interface is a 64-bit number. -/
  given : ∀ r ∈ s.rows, r.handle ≠ 0 ∧ r.handle < s.next ∧ r.interface < 2 ^ 64
  /-- The number of the next handle is no 0. -/
  some : s.next ≠ 0

/-- A call whose interfaces are 64-bit numbers. No program can make another. -/
def Fits : Call UInt64 Id → Prop
  | .create _ interface | .install _ _ interface | .uninstall _ _ interface => interface < 2 ^ 64
  | .replace _ _ old new => old < 2 ^ 64 ∧ new < 2 ^ 64
  | .find .. => True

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

theorem opened_iff {h : UInt64} : s.opened h = true ↔ ∃ r ∈ s.rows, r.handle = h := by
  simp [State.opened]

theorem next_lt {x : UInt64} (h : x + 1 ≠ 0) : x < x + 1 := by
  have := x.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  have : x.toNat ≠ 2 ^ 64 - 1 := fun e => h (by
    rw [← UInt64.toNat_inj, UInt64.toNat_add, e]; rfl)
  simp only [UInt64.toNat_one]
  omega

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

theorem step_good (g : Good room s) (call : Call UInt64 Id) (f : Fits call) :
    Good room (step room s call).1 := by
  have keep : ∀ r ∈ s.rows, r.handle ≠ 0 ∧ r.handle < s.next ∧ r.interface < 2 ^ 64 := g.given
  cases call with
  | create id n =>
    simp only [step]
    split
    next => exact g
    next c =>
      rw [not_or] at c
      have lt := next_lt c.1
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_, c.1⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨g.once, by simp, fun a ha b hb e => ?_⟩
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        rw [hb, Prod.mk.injEq] at e
        have := (keep r hr).2.1
        rw [e.1] at this
        exact UInt64.lt_irrefl _ this
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact ⟨(keep r hr).1, UInt64.lt_trans (keep r hr).2.1 lt, (keep r hr).2.2⟩
        · cases List.mem_singleton.mp hr
          exact ⟨g.some, lt, f⟩
  | install h id n =>
    simp only [step]
    split
    next => exact g
    next no =>
      split
      next => exact g
      next o =>
        split
        next => exact g
        next =>
          refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_, g.some⟩
          · rw [List.map_append, List.nodup_append]
            refine ⟨g.once, by simp, fun a ha b hb e => no ?_⟩
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
            rw [hb, Prod.mk.injEq] at e
            exact List.any_eq_true.mpr ⟨r, hr, by simp [names, e]⟩
          · intro r hr
            rcases List.mem_append.mp hr with hr | hr
            · exact keep r hr
            · cases List.mem_singleton.mp hr
              obtain ⟨r, hr, e⟩ := opened_iff.mp (by simpa using o)
              exact ⟨e ▸ (keep r hr).1, e ▸ (keep r hr).2.1, f⟩
  | uninstall h id n =>
    simp only [step]
    split
    next i e =>
      refine ⟨Nat.le_trans (List.length_eraseIdx_le ..) g.fits, ?_,
        fun r hr => keep r (List.mem_of_mem_eraseIdx hr), g.some⟩
      exact g.once.sublist ((List.eraseIdx_sublist ..).map _)
    next => exact g
  | replace h id old new =>
    simp only [step]
    split
    next i e =>
      obtain ⟨l, t, -⟩ := List.findIdx?_eq_some_iff_getElem.mp e
      have t : s.rows[i] = ⟨h, id, old⟩ := by simpa using t
      refine ⟨by simpa using g.fits, ?_, fun r hr => ?_, g.some⟩
      · have : ((s.rows.set i ⟨h, id, new⟩).map fun r => (r.handle, r.id)) =
            s.rows.map fun r => (r.handle, r.id) := by
          refine List.ext_getElem (by simp) fun j h1 h2 => ?_
          simp only [List.getElem_map, List.getElem_set]
          split
          next e => subst e; rw [t]
          next => rfl
        rw [this]; exact g.once
      · rcases List.mem_or_eq_of_mem_set hr with hr | rfl
        · exact keep r hr
        · have := keep _ (List.getElem_mem l)
          rw [t] at this
          exact ⟨this.1, this.2.1, f.2⟩
    next => exact g
  | find h id =>
    simp only [step]
    split <;> exact g

theorem fresh_good (room : Nat) : Good room fresh :=
  ⟨by simp [fresh], by simp [fresh], by simp [fresh], by decide⟩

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

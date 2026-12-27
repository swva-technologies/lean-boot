-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Variables
import LeanBoot.Promises.Spec

/-!
# Variables: the specification keeps the promises

Nothing here is about the running code.
-/

namespace LeanBoot.Spec.Variables

open LeanBoot.Variables

variable {room : Nat} {s : State}

/-- A name of a variable: whose it is, and its bytes. -/
abbrev Name := Id × List UInt8

/-- The name of a variable. -/
def Entry.key (e : Entry) : Name := (e.vendor, e.name)

/-- What every state that calls lead to has. -/
structure Good (room : Nat) (s : State) : Prop where
  /-- The variables fit. -/
  fits : total s.entries ≤ capacity room
  /-- No two have the same name. -/
  once : (s.entries.map Entry.key).Nodup

theorem is_iff {e : Entry} {v : Id} {n : List UInt8} : e.is v n = true ↔ e.key = (v, n) := by
  simp [Entry.is, Entry.key]

theorem same_key {l : List Entry} (h : (l.map Entry.key).Nodup) {e e' : Entry} (he : e ∈ l)
    (he' : e' ∈ l) (k : e.key = e'.key) : e = e' := by
  induction l with
  | nil => cases he
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp he with a | a <;> rcases List.mem_cons.mp he' with b | b
    · rw [a, b]
    · exact absurd (a ▸ k ▸ List.mem_map_of_mem b) h.1
    · exact absurd (b ▸ k ▸ List.mem_map_of_mem a) h.1
    · exact ih h.2 a b

/-- A search for a name finds the one variable that has it. -/
theorem find_iff {l : List Entry} (h : (l.map Entry.key).Nodup) {q : Entry → Bool} {v : Id}
    {n : List UInt8} {e : Entry} : l.find? (fun e => e.is v n && q e) = some e ↔
      e ∈ l ∧ e.key = (v, n) ∧ q e = true := by
  constructor
  · intro f
    have t := List.find?_some f
    simp only [Bool.and_eq_true, is_iff] at t
    exact ⟨List.mem_of_find?_eq_some f, t⟩
  · rintro ⟨m, k, t⟩
    cases f : l.find? fun e => e.is v n && q e with
    | none =>
      have := List.find?_eq_none.mp f e m
      exact absurd (by simp [is_iff, k, t]) this
    | some e' =>
      have t' := List.find?_some f
      simp only [Bool.and_eq_true, is_iff] at t'
      rw [same_key h (List.mem_of_find?_eq_some f) m (t'.1.trans k.symm)]

theorem find_none {l : List Entry} {q : Entry → Bool} {v : Id} {n : List UInt8} :
    l.find? (fun e => e.is v n && q e) = none ↔ ∀ e ∈ l, e.key = (v, n) → q e = false := by
  simp only [List.find?_eq_none, Bool.and_eq_true, is_iff, not_and, Bool.not_eq_true]

/-- The variables without the one of this name. -/
def others (s : State) (v : Id) (n : List UInt8) : List Entry := s.entries.filter fun e => !e.is v n

theorem mem_others {v : Id} {n : List UInt8} {e : Entry} :
    e ∈ others s v n ↔ e ∈ s.entries ∧ e.key ≠ (v, n) := by
  simp only [others, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, is_iff, ne_eq]

theorem others_once (g : Good room s) (v : Id) (n : List UInt8) :
    ((others s v n).map Entry.key).Nodup :=
  g.once.sublist (List.filter_sublist.map _)

theorem total_filter (l : List Entry) (p : Entry → Bool) : total (l.filter p) ≤ total l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    simp only [total, List.filter_cons] at *
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

/-- What an accepted write leaves: nothing of this name, or the new variable at the end. -/
theorem write_changes (room : Nat) (s : State) (more : Bool) (new : Entry) :
    (write room s more new).1 = s ∧ ((write room s more new).2 = .done → more = true ∧ new.data = []) ∨
    s.ended = false ∧ (write room s more new).2 = .done ∧
      (more = false ∧ (new.data = [] ∨ new.attributes.toNat / 2 % 4 = 0) ∧
          (write room s more new).1 = ⟨others s new.vendor new.name, s.ended⟩ ∨
        ¬(more = false ∧ (new.data = [] ∨ new.attributes.toNat / 2 % 4 = 0)) ∧
        (∀ e, s.entries.find? (·.is new.vendor new.name) = some e → e.attributes = new.attributes) ∧
        ∃ whole : Entry, whole = { new with data :=
              (if more then ((s.entries.find? (·.is new.vendor new.name)).map (·.data)).getD [] else []) ++
                new.data } ∧
          total (others s new.vendor new.name) + whole.size ≤ capacity room ∧
          (write room s more new).1 = ⟨others s new.vendor new.name ++ [whole], s.ended⟩) := by
  unfold write
  dsimp only
  split
  next => exact .inl ⟨rfl, nofun⟩
  next h =>
    have h : s.ended = false := by simpa using h
    split
    next c =>
      split
      next => exact .inr ⟨h, rfl, .inl ⟨by simpa using c.1, c.2, rfl⟩⟩
      next => exact .inl ⟨rfl, nofun⟩
    next c =>
      split
      next c' =>
        exact .inl ⟨rfl, fun _ => ⟨by cases more <;> simp_all, c'⟩⟩
      next =>
        split
        next => exact .inl ⟨rfl, nofun⟩
        next a =>
          generalize (if more = true then
            (Option.map (fun x => x.data) (List.find? (fun x => x.is new.vendor new.name) s.entries)).getD []
            else []) = before
          split
          next => exact .inl ⟨rfl, nofun⟩
          next f =>
            rw [not_or] at f
            refine .inr ⟨h, rfl, .inr ⟨by simpa using c, fun e he => ?_, _, rfl,
              Nat.le_of_not_lt f.2, rfl⟩⟩
            rw [he] at a; simpa using a

theorem write_good (g : Good room s) (more : Bool) (new : Entry) : Good room (write room s more new).1 := by
  rcases write_changes room s more new with ⟨e, -⟩ | ⟨-, -, ⟨-, -, e⟩ | ⟨-, -, whole, w, f, e⟩⟩
  · rw [e]; exact g
  · rw [e]
    exact ⟨Nat.le_trans (total_filter _ _) g.fits, others_once g _ _⟩
  · rw [e]
    refine ⟨by simpa [total] using f, ?_⟩
    dsimp only
    rw [List.map_append, List.nodup_append]
    refine ⟨others_once g _ _, by simp, fun a ha b hb e => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    exact (mem_others.mp hx).2 (e.trans (hb.trans (by rw [w]; rfl)))

theorem write_ended (more : Bool) (new : Entry) : (write room s more new).1.ended = s.ended := by
  rcases write_changes room s more new with ⟨e, -⟩ | ⟨-, -, ⟨-, -, e⟩ | ⟨-, -, whole, w, f, e⟩⟩ <;> rw [e]

/-! ## As a machine -/

/-- The promises' value of a variable. -/
def Entry.value (e : Entry) : Value := ⟨e.data, e.runtime⟩

/-- UEFI's attributes for a value: boot services can read it, and perhaps the operating system. -/
def attributesOf (value : Value) : UInt64 := if value.runtime then 6 else 2

/-- The variable that a call names. -/
def entryOf (name : Name) (value : Value) : Entry := ⟨name.1, name.2, attributesOf value, value.data⟩

/-- A call whose lengths are 64-bit numbers. No program can make another. -/
def Fits : Call Name → Prop
  | .write name value | .append name value =>
    name.2.length < 2 ^ 64 ∧ value.data.length < 2 ^ 64
  | .exit => True

instance (call : Call Name) : Decidable (Fits call) := by
  cases call <;> unfold Fits <;> infer_instance

/-- What a call leads to, and its answer. -/
def step (room : Nat) (s : State) : Call Name → State × Answer
  | .write name value => write room s false (entryOf name value)
  | .append name value => write room s true (entryOf name value)
  | .exit => if s.ended then (s, .ended) else (s.close, .done)

/-- What a read finds. -/
def State.read (s : State) (name : Name) : Option Value := (s.find name.1 name.2).map Entry.value

/-- The specification as a machine. -/
def model (room : Nat) : Machine Name where
  State := State
  start s := s = fresh
  step s call := if Fits call then ((step room s call).1, (step room s call).2 = .done) else (s, false)
  read := State.read
  ended := State.ended
  capacity := 8 * capacity room

theorem fresh_good (room : Nat) : Good room fresh := ⟨by simp [fresh, total], by simp [fresh]⟩

theorem step_good (g : Good room s) (call : Call Name) : Good room (step room s call).1 := by
  cases call with
  | write => exact write_good g _ _
  | append => exact write_good g _ _
  | exit =>
    show Good room (if s.ended = true then (s, Answer.ended) else (s.close, Answer.done)).1
    by_cases h : s.ended = true
    · rw [ite_eq_left h]; exact g
    · rw [ite_eq_right h]; exact ⟨g.fits, g.once⟩

theorem model_step (call : Call Name) : (model room).step s call = (s, false) ∨
    (model room).step s call = ((step room s call).1, decide ((step room s call).2 = .done)) := by
  show ite _ _ _ = _ ∨ ite _ _ _ = _
  by_cases f : Fits call
  · exact .inr (ite_eq_left f)
  · exact .inl (ite_eq_right f)

theorem reach_good (h : Reachable (model room).start (model room).step s) : Good room s := by
  induction h with
  | start e => rw [show _ = fresh from e]; exact fresh_good room
  | step c _ ih =>
    rcases model_step (room := room) c with e | e
    · rw [e]; exact ih
    · rw [e]; exact step_good ih c

theorem runtime_of (name : Name) (value : Value) : (entryOf name value).value = value := by
  obtain ⟨d, r⟩ := value
  cases r <;> simp [entryOf, Entry.value, Entry.runtime, attributesOf]

theorem attributes_of (name : Name) (value : Value) :
    ¬ (entryOf name value).attributes.toNat / 2 % 4 = 0 := by
  obtain ⟨d, r⟩ := value
  cases r <;> simp [entryOf, attributesOf]

theorem find_plain (h : s.ended = false) (v : Id) (n : List UInt8) :
    s.find v n = s.entries.find? (·.is v n) := by
  unfold State.find State.shows
  simp [h]

theorem read_other (g : Good room s) (more : Bool) (new : Entry) {name : Name} (ne : name ≠ new.key) :
    (write room s more new).1.read name = s.read name := by
  have key : ∀ l : List Entry, (∀ e ∈ l, e.key = new.key) →
      Good room ⟨others s new.vendor new.name ++ l, s.ended⟩ →
      State.read ⟨others s new.vendor new.name ++ l, s.ended⟩ name = s.read name := by
    intro l hl g'
    unfold State.read
    congr 1
    refine Option.ext fun e => ?_
    unfold State.find
    rw [find_iff g'.once, find_iff g.once]
    show _ ∧ _ ∧ State.shows _ e = true ↔ _ ∧ _ ∧ State.shows _ e = true
    simp only [List.mem_append, mem_others, State.shows]
    constructor
    · rintro ⟨⟨h, -⟩ | h, k, q⟩
      · exact ⟨h, k, q⟩
      · exact absurd (k.symm.trans (hl e h)) ne
    · rintro ⟨h, k, q⟩
      exact ⟨.inl ⟨h, fun x => ne (k.symm.trans x)⟩, k, q⟩
  have g' := write_good g more new
  rcases write_changes room s more new with ⟨e, -⟩ | ⟨-, -, ⟨-, -, e⟩ | ⟨-, -, whole, w, f, e⟩⟩
  · rw [e]
  · rw [e] at g' ⊢
    have := key [] (by simp) (by simpa using g')
    simpa using this
  · rw [e] at g' ⊢
    exact key [whole] (by intro x hx; cases List.mem_singleton.mp hx; rw [w]; rfl) g'

/-- The bytes that a read of any names finds are in different variables. -/
theorem sum_le (q : Entry → Bool) : ∀ (l : List Entry) (names : List Name), names.Nodup →
    (names.map fun name => ((l.find? fun e => e.is name.1 name.2 && q e).map (·.data.length)).getD 0).sum ≤
      8 * total l := by
  intro l
  induction l with
  | nil =>
    intro names _
    have : ∀ l : List Name, (l.map fun _ => 0).sum = 0 := fun l => by induction l <;> simp_all
    simp [this]
  | cons e l ih =>
    intro names hn
    have one : ∀ names : List Name, names.Nodup →
        (names.map fun name => if name = e.key then e.data.length else 0).sum ≤ e.data.length ∧
        (e.key ∉ names → (names.map fun name => if name = e.key then e.data.length else 0).sum = 0) := by
      intro names
      induction names with
      | nil => intro _; simp
      | cons x names ih =>
        intro hn
        rw [List.nodup_cons] at hn
        obtain ⟨i1, i2⟩ := ih hn.2
        simp only [List.map_cons, List.sum_cons, List.mem_cons, not_or]
        by_cases c : x = e.key
        · subst c
          rw [ite_eq_left rfl, i2 hn.1]
          exact ⟨Nat.le_refl _, fun h => absurd rfl h.1⟩
        · rw [ite_eq_right c]
          exact ⟨by omega, fun h => by rw [i2 h.2]⟩
    have split_ : ∀ names : List Name,
        (names.map fun name =>
          (((e :: l).find? fun e => e.is name.1 name.2 && q e).map (·.data.length)).getD 0).sum ≤
        (names.map fun name => if name = e.key then e.data.length else 0).sum +
        (names.map fun name =>
          ((l.find? fun e => e.is name.1 name.2 && q e).map (·.data.length)).getD 0).sum := by
      intro names
      induction names with
      | nil => simp
      | cons x names ih =>
        simp only [List.map_cons, List.sum_cons]
        have : (((e :: l).find? fun e => e.is x.1 x.2 && q e).map (·.data.length)).getD 0 ≤
            (if x = e.key then e.data.length else 0) +
              ((l.find? fun e => e.is x.1 x.2 && q e).map (·.data.length)).getD 0 := by
          rw [List.find?_cons]
          split
          next h =>
            simp only [Bool.and_eq_true, is_iff] at h
            rw [ite_eq_left h.1.symm]
            exact Nat.le_add_right _ _
          next => exact Nat.le_add_left _ _
        omega
    have a := split_ names
    have b := (one names hn).1
    have c := ih names hn
    have d : e.data.length ≤ 8 * e.size := by unfold Entry.size wordsFor; omega
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem model_kept (room : Nat) : Promise (model room) where
  reads_last_write s name value r done := by
    have g := reach_good r
    rcases model_step (room := room) (s := s) (.write name value) with e | e
    · rw [e] at done; cases done
    · rw [e] at done ⊢
      have done : (write room s false (entryOf name value)).2 = .done := of_decide_eq_true done
      show (write room s false (entryOf name value)).1.read name = _
      have g' := write_good g false (entryOf name value)
      rcases write_changes room s false (entryOf name value) with
        ⟨-, no⟩ | ⟨-, -, ⟨-, c, e⟩ | ⟨c, -, whole, w, f, e⟩⟩
      · cases (no done).1
      · have c : value.data = [] := c.resolve_right (attributes_of name value)
        rw [ite_eq_left c, e]
        unfold State.read State.find
        rw [Option.map_eq_none_iff, find_none]
        intro x hx k
        exact absurd k (mem_others.mp hx).2
      · have c : ¬ value.data = [] := fun h => c ⟨rfl, .inl h⟩
        rw [ite_eq_right c]
        rw [e] at g' ⊢
        have w : whole = entryOf name value := w
        unfold State.read
        rw [show State.find _ name.1 name.2 = some whole from
          (find_iff g'.once).mpr ⟨by simp, by rw [w]; rfl, ?_⟩, Option.map_some, w, runtime_of]
        have : s.ended = false := by
          cases h : s.ended
          · rfl
          · simp [write, h] at done
        simp [State.shows, this]
  reads_append s name value r some_ done := by
    have g := reach_good r
    rcases model_step (room := room) (s := s) (.append name value) with e | e
    · rw [e] at done; cases done
    · rw [e] at done ⊢
      have done : (write room s true (entryOf name value)).2 = .done := of_decide_eq_true done
      show (write room s true (entryOf name value)).1.read name = _
      have g' := write_good g true (entryOf name value)
      rcases write_changes room s true (entryOf name value) with
        ⟨-, no⟩ | ⟨h, -, ⟨c, -, -⟩ | ⟨-, a, whole, w, f, e⟩⟩
      · exact absurd (no done).2 some_
      · cases c
      · rw [e] at g' ⊢
        have old : s.read name = (s.entries.find? (·.is name.1 name.2)).map Entry.value := by
          unfold State.read; rw [find_plain h]
        have w : whole = { entryOf name value with data :=
          ((s.entries.find? (·.is name.1 name.2)).map (·.data)).getD [] ++ value.data } := w
        show State.read _ name = some { value with
          data := ((s.read name).map (·.data)).getD [] ++ value.data }
        rw [old]
        unfold State.read
        rw [show State.find _ name.1 name.2 = some whole from
          (find_iff g'.once).mpr ⟨by simp, by rw [w]; rfl, by simp [State.shows, h]⟩, Option.map_some, w,
          Option.map_map]
        have := congrArg Value.runtime (runtime_of name value)
        unfold Entry.value at this ⊢
        dsimp only at this ⊢
        congr 2
  others_unchanged s name other value r ne := by
    have g := reach_good r
    constructor
    · rcases model_step (room := room) (s := s) (.write name value) with e | e <;> rw [e]
      exact read_other g false (entryOf name value) ne
    · rcases model_step (room := room) (s := s) (.append name value) with e | e <;> rw [e]
      exact read_other g true (entryOf name value) ne
  refused_unchanged s call _ no := by
    rcases model_step (room := room) (s := s) call with e | e
    · rw [e]
    · rw [e] at no ⊢
      have no : (step room s call).2 ≠ .done := by simpa using no
      cases call with
      | write name value =>
        rcases write_changes room s false (entryOf name value) with ⟨e, -⟩ | ⟨-, d, -⟩
        · exact e
        · exact absurd d no
      | append name value =>
        rcases write_changes room s true (entryOf name value) with ⟨e, -⟩ | ⟨-, d, -⟩
        · exact e
        · exact absurd d no
      | exit =>
        simp only [step] at no ⊢
        split
        · rfl
        · next h => rw [ite_eq_right h] at no; exact absurd rfl no
  within_size s names r hn := by
    have g := reach_good r
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left 8 g.fits)
    have := sum_le s.shows s.entries names hn
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    congr 2
    funext name
    show Option.getD (Option.map _ (Option.map _ _)) _ = _
    rw [Option.map_map]; rfl
  ends_at_exit s := by
    refine ⟨fun h => by rw [show s = fresh from h]; rfl, fun name value _ => ⟨?_, ?_⟩⟩
    · rcases model_step (room := room) (s := s) (.write name value) with e | e <;> rw [e]
      exact write_ended _ _
    · rcases model_step (room := room) (s := s) (.append name value) with e | e <;> rw [e]
      exact write_ended _ _
  exit_keeps_runtime s name r h := by
    have g := reach_good r
    have h : s.ended = false := h
    have e : (model room).step s .exit = (s.close, true) := by
      refine (ite_eq_left (e := (s, false)) (show Fits .exit from trivial)).trans ?_
      simp [step, h]; rfl
    rw [e]
    refine ⟨rfl, ?_⟩
    show (s.close.find name.1 name.2).map Entry.value =
      ((s.find name.1 name.2).map Entry.value).filter (·.runtime)
    rw [find_plain h]
    have plain : ∀ e, s.entries.find? (·.is name.1 name.2) = some e ↔
        e ∈ s.entries ∧ e.key = (name.1, name.2) := fun e => by
      have := find_iff (q := fun _ => true) (v := name.1) (n := name.2) (e := e) g.once
      simpa using this
    have after : ∀ e, s.close.find name.1 name.2 = some e ↔
        e ∈ s.entries ∧ e.key = (name.1, name.2) ∧ e.runtime = true := fun e => by
      refine (find_iff (l := s.entries) g.once).trans ?_
      simp [State.shows, State.close]
    cases c : s.entries.find? (·.is name.1 name.2) with
    | none =>
      cases c' : s.close.find name.1 name.2 with
      | none => rfl
      | some e =>
        have := (after e).mp c'
        rw [(plain e).mpr ⟨this.1, this.2.1⟩] at c; cases c
    | some e =>
      have he := (plain e).mp c
      cases q : e.runtime with
      | true => rw [(after e).mpr ⟨he.1, he.2, q⟩]; simp [Option.filter, Entry.value, q]
      | false =>
        have : s.close.find name.1 name.2 = none := by
          cases c' : s.close.find name.1 name.2 with
          | none => rfl
          | some e' =>
            have h' := (after e').mp c'
            rw [same_key g.once h'.1 he.1 (h'.2.1.trans he.2.symm), q] at h'
            cases h'.2.2
        rw [this]; simp [Option.filter, Entry.value, q]
  read_only_after s call _ h := by
    have h : s.ended = true := h
    rcases model_step (room := room) (s := s) call with e | e
    · rw [e]
    · rw [e]
      cases call <;> simp [step, write, h]

end LeanBoot.Spec.Variables

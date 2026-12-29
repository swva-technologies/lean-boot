-- SPDX-License-Identifier: MIT
import LeanBoot.Variables.Refinement

/-!
# Variables: words that a store leaves alone
-/

namespace LeanBoot.Core.Variables

open LeanBoot.Spec.Variables

variable {w : UInt64} {m m' : Mem w}

/-! ## Loads and stores -/

theorem store_low {i v : UInt64} {j : Nat} (h : j < 32) : (store m i v).read j = m.read j := by
  unfold store
  split
  next c =>
    rw [UInt64.lt_iff_toNat_lt, last_eq m] at c
    rw [Mem.read_set, place_eq c]; exact ite_eq_right (by omega)
  next => rfl

end LeanBoot.Core.Variables

/-!
# Variables: the specification keeps the promises

Nothing in this part is about the running code.
-/

namespace LeanBoot.Spec.Variables

open LeanBoot.Variables

variable {room : Nat} {s : State}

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

theorem write_ended (more : Bool) (new : Entry) : (write room s more new).1.ended = s.ended := by
  rcases write_changes room s more new with ⟨e, -⟩ | ⟨-, -, ⟨-, e⟩ | ⟨-, -, whole, w, f, e⟩⟩ <;> rw [e]

/-! ## As a machine -/

/-- The promises' value of a variable. -/
def Entry.value (e : Entry) : Value := ⟨e.data, e.runtime, e.attributes.toNat % 2 = 1⟩

/-- UEFI's attributes for a value: boot services can read it, and perhaps the operating system, and perhaps it
lasts. -/
def attributesOf (value : Value) : UInt64 :=
  match value.runtime, value.lasts with
  | false, false => 2
  | false, true => 3
  | true, false => 6
  | true, true => 7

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

/-- What there is, whether or not it can be read. -/
def State.holds (s : State) (name : Name) : Option Value :=
  (s.entries.find? (·.is name.1 name.2)).map Entry.value

/-- The specification as a machine. -/
def model (room : Nat) : Machine Name where
  State := State
  start s := s = fresh
  step s call := if Fits call then ((step room s call).1, (step room s call).2 = .done) else (s, false)
  read := State.read
  holds := State.holds
  ended := State.ended
  capacity := 8 * capacity room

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
  obtain ⟨d, r, l⟩ := value
  cases r <;> cases l <;> simp [entryOf, Entry.value, Entry.runtime, attributesOf]

theorem attributes_of (name : Name) (value : Value) :
    ¬ (entryOf name value).attributes.toNat / 2 % 4 = 0 := by
  obtain ⟨d, r, l⟩ := value
  cases r <;> cases l <;> simp [entryOf, attributesOf]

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
  rcases write_changes room s more new with ⟨e, -⟩ | ⟨-, -, ⟨-, e⟩ | ⟨-, -, whole, w, f, e⟩⟩
  · rw [e]
  · rw [e] at g' ⊢
    have := key [] (by simp) (by simpa using g')
    simpa using this
  · rw [e] at g' ⊢
    exact key [whole] (by intro x hx; cases List.mem_singleton.mp hx; rw [w]; rfl) g'

theorem holds_other (g : Good room s) (more : Bool) (new : Entry) {name : Name} (ne : name ≠ new.key) :
    (write room s more new).1.holds name = s.holds name := by
  have plain : ∀ {s : State}, Good room s → ∀ e, s.entries.find? (·.is name.1 name.2) = some e ↔
      e ∈ s.entries ∧ e.key = (name.1, name.2) := fun g e => by
    simpa using find_iff (q := fun _ => true) (v := name.1) (n := name.2) (e := e) g.once
  have g' := write_good g more new
  unfold State.holds
  congr 1
  refine Option.ext fun e => ?_
  rw [plain g', plain g]
  rcases write_changes room s more new with ⟨a, -⟩ | ⟨-, -, ⟨-, a⟩ | ⟨-, -, whole, w, f, a⟩⟩ <;> rw [a]
  · simp only [mem_others]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun x => ne (h.2.symm.trans x)⟩, h.2⟩⟩
  · simp only [List.mem_append, mem_others, List.mem_singleton]
    constructor
    · rintro ⟨⟨h, -⟩ | h, k⟩
      · exact ⟨h, k⟩
      · exact absurd (k.symm.trans (by rw [h, w]; rfl)) ne
    · exact fun h => ⟨.inl ⟨h.1, fun x => ne (h.2.symm.trans x)⟩, h.2⟩

theorem lasting_value {e : Entry} (h : e.lasting = true) : e.value.runtime = true ∧ e.value.lasts = true := by
  have h : e.attributes = 7 := by simpa [Entry.lasting] using h
  simp [Entry.value, Entry.runtime, h]

/-- Once boot services have ended, a write that changes a variable finds a lasting one or none, and leaves a
lasting one or none. -/
theorem write_lasting (g : Good room s) (h : s.ended = true) (more : Bool) (new : Entry)
    (change : (write room s more new).1.holds new.key ≠ s.holds new.key) (value : Value)
    (is : s.holds new.key = some value ∨ (write room s more new).1.holds new.key = some value) :
    value.runtime = true ∧ value.lasts = true := by
  have g' := write_good g more new
  rcases write_changes room s more new with ⟨a, -⟩ | ⟨may, -, q⟩
  · rw [a] at change; exact absurd rfl change
  have may : (∀ e, s.entries.find? (·.is new.vendor new.name) = some e → e.lasting = true) ∧
      (removes more new = false → new.lasting = true) := by
    unfold State.forbids at may
    rw [h] at may
    simp only [true_and, decide_eq_false_iff_not, not_or, not_and, Bool.not_eq_true'] at may
    refine ⟨fun e he => ?_, fun r => ?_⟩
    · have := may.1; rw [he] at this; simpa using this
    · simpa using may.2 r
  rcases is with is | is
  · unfold State.holds at is
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp is
    exact lasting_value (may.1 e he)
  · unfold State.holds at is
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp is
    have k := List.find?_some he
    have k : e.is new.vendor new.name = true := k
    have m := List.mem_of_find?_eq_some he
    rcases q with ⟨-, a⟩ | ⟨r, -, whole, w, -, a⟩ <;> rw [a] at m
    · exact absurd (is_iff.mp k) (mem_others.mp m).2
    · rcases List.mem_append.mp m with m | m
      · exact absurd (is_iff.mp k) (mem_others.mp m).2
      · rw [List.mem_singleton.mp m, w]
        exact lasting_value (e := { new with data := _ }) (may.2 r)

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

/-- What a write that is not forbidden puts there can be seen. -/
theorem shown {more : Bool} {new : Entry} (may : s.forbids more new = false)
    (c : removes more new = false) : (!s.ended || new.runtime) = true := by
  cases h : s.ended with
  | false => rfl
  | true =>
    unfold State.forbids at may
    rw [h, c] at may
    simp [Entry.lasting] at may
    simp [Entry.runtime, may.2]

theorem read_shown {name : Name}
    (h : ∀ e, s.entries.find? (·.is name.1 name.2) = some e → s.shows e = true) :
    s.read name = s.holds name := by
  unfold State.read State.holds State.find
  congr 1
  cases c : s.entries.find? (·.is name.1 name.2) with
  | none => exact List.find?_eq_none.mpr fun x hx => by simp [List.find?_eq_none.mp c x hx]
  | some e =>
    obtain ⟨k, pre, post, l, no⟩ := List.find?_eq_some_iff_append.mp c
    rw [l]
    exact Core.Variables.find_eq (q := fun e => e.is name.1 name.2 && s.shows e) (by simp [k, h e c])
      fun x hx => by have := no x hx; simp_all

/-- Once boot services have ended, a read finds only what is marked for run time. -/
theorem read_filter (g : Good room s) (h : s.ended = true) (name : Name) :
    s.read name = (s.holds name).filter (·.runtime) := by
  cases c : s.entries.find? (·.is name.1 name.2) with
  | none =>
    rw [read_shown fun e he => by rw [c] at he; cases he]
    unfold State.holds; rw [c]; rfl
  | some e =>
    cases q : e.runtime with
    | true =>
      rw [read_shown fun x hx => by rw [c] at hx; cases hx; simp [State.shows, q]]
      unfold State.holds; rw [c]; simp [Option.filter, Entry.value, q]
    | false =>
      have : s.find name.1 name.2 = none := by
        refine find_none.mpr fun x hx k => ?_
        have he := And.intro (List.mem_of_find?_eq_some c) (List.find?_some c)
        rw [same_key g.once hx he.1 (k.trans (is_iff.mp (by simpa using he.2)).symm)]
        simp [State.shows, h, q]
      unfold State.read State.holds; rw [this, c]; simp [Option.filter, Entry.value, q]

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
        ⟨-, no⟩ | ⟨may, -, ⟨c, e⟩ | ⟨c, -, whole, w, f, e⟩⟩
      · cases (no done).1
      · have c : value.data = [] := by
          simp only [removes, decide_eq_true_eq] at c
          exact c.2.resolve_right (attributes_of name value)
        rw [ite_eq_left c, e]
        unfold State.read State.find
        rw [Option.map_eq_none_iff, find_none]
        intro x hx k
        exact absurd k (mem_others.mp hx).2
      · have visible := shown may c
        have c : ¬ value.data = [] := fun h => by
          have h : (entryOf name value).data = [] := h
          simp [removes, h] at c
        rw [ite_eq_right c]
        rw [e] at g' ⊢
        have w : whole = entryOf name value := w
        unfold State.read
        rw [show State.find _ name.1 name.2 = some whole from
          (find_iff g'.once).mpr ⟨by simp, by rw [w]; rfl, by rw [w]; exact visible⟩, Option.map_some, w,
          runtime_of]
  reads_append s name value r some_ done := by
    have g := reach_good r
    rcases model_step (room := room) (s := s) (.append name value) with e | e
    · rw [e] at done; cases done
    · rw [e] at done ⊢
      have done : (write room s true (entryOf name value)).2 = .done := of_decide_eq_true done
      show (write room s true (entryOf name value)).1.read name = _
      have g' := write_good g true (entryOf name value)
      rcases write_changes room s true (entryOf name value) with
        ⟨-, no⟩ | ⟨may, -, ⟨c, -⟩ | ⟨c, a, whole, w, f, e⟩⟩
      · exact absurd (no done).2 some_
      · simp [removes] at c
      · have visible := shown may c
        rw [e] at g' ⊢
        have old : s.read name = (s.entries.find? (·.is name.1 name.2)).map Entry.value := by
          refine (read_shown fun x hx => ?_)
          unfold State.shows
          unfold Entry.runtime at visible ⊢
          rw [a x hx]; exact visible
        have w : whole = { entryOf name value with data :=
          ((s.entries.find? (·.is name.1 name.2)).map (·.data)).getD [] ++ value.data } := w
        show State.read _ name = some { value with
          data := ((s.read name).map (·.data)).getD [] ++ value.data }
        rw [old]
        unfold State.read
        rw [show State.find _ name.1 name.2 = some whole from
          (find_iff g'.once).mpr ⟨by simp, by rw [w]; rfl, by rw [w]; exact visible⟩, Option.map_some, w,
          Option.map_map]
        have t := congrArg Value.runtime (runtime_of name value)
        have l := congrArg Value.lasts (runtime_of name value)
        unfold Entry.value at t l ⊢
        dsimp only at t l ⊢
        rw [l]
        exact congrArg (fun r => some (Value.mk _ r _)) t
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
    show s.close.read name = (s.read name).filter (·.runtime)
    rw [read_filter (s := s.close) ⟨g.fits, g.once⟩ rfl, read_shown (s := s) fun _ _ => by simp [State.shows, h]]
    rfl
  read_shows s name r := by
    have g := reach_good r
    show s.read name = if s.ended then _ else _
    cases h : s.ended with
    | true => exact read_filter g h name
    | false => exact read_shown fun _ _ => by simp [State.shows, h]
  only_lasting_after s call r h := by
    have g := reach_good r
    have h : s.ended = true := h
    constructor
    · intro name change value is
      rcases model_step (room := room) (s := s) call with e | e
      · rw [e] at change; exact absurd rfl change
      rw [e] at change is
      cases call with
      | write other v =>
        by_cases c : name = other
        · subst c; exact write_lasting g h false (entryOf name v) change value is
        · exact absurd (holds_other g false (entryOf other v) c) change
      | append other v =>
        by_cases c : name = other
        · subst c; exact write_lasting g h true (entryOf name v) change value is
        · exact absurd (holds_other g true (entryOf other v) c) change
      | exit => simp only [step, h] at change; exact absurd rfl change
    · rcases model_step (room := room) (s := s) .exit with e | e <;> rw [e]
      simp [step, h]

end LeanBoot.Spec.Variables

/-!
# Variables: the core that runs keeps the promises

The store as a machine, for the promises of `LeanBoot.Variables.Promise`.
-/

namespace LeanBoot.Core.Variables

open LeanBoot.Spec.Variables
open Mem (word put)

variable {n d w : UInt64} {m m' : Mem w} {p : UInt64} {e : Entry}

/-! ## The core as a machine -/

/-- Words that hold a state. -/
def Sizes.hold (c : Sizes) (s : State) : Mem c.words :=
  c.mem fun j =>
    if j = 2 then .ofNat (total s.entries)
    else if j = 3 then if s.ended then 1 else 0
    else (encodeAll s.entries).getD (j - 32) 0

theorem hold_at (c : Sizes) {s : State} (g : Good (room c.words) s) : At (c.hold s) s := by
  have fits : total s.entries ≤ room c.words := Nat.le_trans g.fits (Nat.sub_le _ _)
  have enough := c.enough
  have lt := c.words.toNat_lt
  have f := fits
  unfold room at f
  have at_ : ∀ j, j < c.words.toNat → (c.hold s).read j =
      if j = 2 then .ofNat (total s.entries) else if j = 3 then if s.ended then 1 else 0
      else (encodeAll s.entries).getD (j - 32) 0 := by
    intro j hj
    simp only [Sizes.hold, Sizes.mem, Mem.read, Mem.words_holding, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      dite_eq_left hj, Option.getD_some]
  refine ⟨⟨?_, fun j hj => ?_, fits⟩, ?_⟩
  · rw [at_ 2 (by omega), ite_eq_left rfl, ofNat_nat (by omega)]
  · have hj' := hj
    rw [encodeAll_length] at hj'
    rw [at_ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show 32 + 0 + j - 32 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  · rw [at_ 3 (by omega), ite_eq_right (by decide), ite_eq_left rfl]

/-- Bytes as an input. -/
noncomputable def inputOf (l : List UInt8) (h : l.length < 2 ^ 64) : Input (.ofNat l.length) :=
  .holding l.toArray (by rw [ofNat_nat h]; simp)

@[simp] theorem bytesOf_input (l : List UInt8) (h : l.length < 2 ^ 64) : bytesOf (inputOf l h) = l := by
  simp [bytesOf, inputOf]

/-- A write as the linked call. -/
noncomputable def asking (more : Bool) (name : Name) (value : LeanBoot.Variables.Value) (hn : name.2.length < 2 ^ 64)
    (hd : value.data.length < 2 ^ 64) : Ask :=
  .set (inputOf name.2 hn) (inputOf value.data hd) name.1.1 name.1.2 (attributesOf value) more

/-- The store that runs. It starts with the linked call, and each step is a linked call on words that
hold the state, and so is a read. No program can pass 2^64 bytes, so there is nothing to run for a
call that does. The firmware ends boot services once, and so asks for it once. -/
noncomputable def table (c : Sizes) : LeanBoot.Variables.Machine Name where
  State := State
  start s := ∃ earlier, s = state (start c.words (c.mem earlier))
  step s
    | .write name value =>
      if h : name.2.length < 2 ^ 64 ∧ value.data.length < 2 ^ 64 then
        let m := (asking false name value h.1 h.2).run (c.hold s)
        (state m, answer m = .done)
      else (s, false)
    | .append name value =>
      if h : name.2.length < 2 ^ 64 ∧ value.data.length < 2 ^ 64 then
        let m := (asking true name value h.1 h.2).run (c.hold s)
        (state m, answer m = .done)
      else (s, false)
    | .exit => if s.ended then (s, false) else (state (Ask.close.run (c.hold s)), true)
  read s name :=
    if h : name.2.length < 2 ^ 64 then
      (found ((Ask.find (inputOf name.2 h) name.1.1 name.1.2).run (c.hold s))).map Entry.value
    else none
  holds := State.holds
  ended := State.ended
  capacity := 8 * capacity (room c.words)

theorem asking_did (c : Sizes) {s : State} (g : Good (room c.words) s) (more : Bool) (name : Name)
    (value : LeanBoot.Variables.Value) (hn : name.2.length < 2 ^ 64) (hd : value.data.length < 2 ^ 64) :
    state ((asking more name value hn hd).run (c.hold s)) =
        (write (room c.words) s more (entryOf name value)).1 ∧
      answer ((asking more name value hn hd).run (c.hold s)) =
        (write (room c.words) s more (entryOf name value)).2 := by
  have q := set_did c.real (hold_at c g) g (inputOf name.2 hn) (inputOf value.data hd) name.1.1 name.1.2
    (attributesOf value) more
  rw [bytesOf_input, bytesOf_input] at q
  exact ⟨q.state.state_eq c.real, q.answer⟩

theorem table_step (c : Sizes) {s : State} (g : Good (room c.words) s)
    (call : LeanBoot.Variables.Call Name) :
    (table c).step s call = (model (room c.words)).step s call := by
  cases call with
  | write name value =>
    by_cases f : name.2.length < 2 ^ 64 ∧ value.data.length < 2 ^ 64
    · refine (dite_eq_left f).trans (Eq.trans ?_ (ite_eq_left (show Fits (.write name value) from f)).symm)
      have q := asking_did c g false name value f.1 f.2
      dsimp only
      rw [q.1, q.2]; rfl
    · exact (dite_eq_right f).trans (ite_eq_right (show ¬ Fits (.write name value) from f)).symm
  | append name value =>
    by_cases f : name.2.length < 2 ^ 64 ∧ value.data.length < 2 ^ 64
    · refine (dite_eq_left f).trans (Eq.trans ?_ (ite_eq_left (show Fits (.append name value) from f)).symm)
      have q := asking_did c g true name value f.1 f.2
      dsimp only
      rw [q.1, q.2]; rfl
    · exact (dite_eq_right f).trans (ite_eq_right (show ¬ Fits (.append name value) from f)).symm
  | exit =>
    refine Eq.trans ?_ (ite_eq_left (e := (s, false)) (show Fits .exit from trivial)).symm
    show (if s.ended = true then (s, false) else (state (Ask.close.run (c.hold s)), true)) =
      ((if s.ended = true then (s, Answer.ended) else (s.close, Answer.done)).1,
        decide ((if s.ended = true then (s, Answer.ended) else (s.close, Answer.done)).2 = .done))
    by_cases e : s.ended = true
    · simp only [ite_eq_left e]; rfl
    · simp only [ite_eq_right e]
      rw [(close_did (hold_at c g)).1.state_eq c.real |> (show state (Ask.close.run (c.hold s)) = _ from ·)]
      rfl

theorem table_read (c : Sizes) {s : State} (g : Good (room c.words) s) (name : Name) :
    (table c).read s name = s.read name := by
  by_cases f : name.2.length < 2 ^ 64
  · refine (dite_eq_left f).trans ?_
    have q := (find_did c.real (hold_at c g) (inputOf name.2 f) name.1.1 name.1.2).2.1
    rw [bytesOf_input] at q
    exact congrArg (Option.map Entry.value) q
  · refine (dite_eq_right f).trans ?_
    have : s.find name.1 name.2 = none := by
      unfold State.find
      rw [find_none]
      intro e he k
      have v : e.size ≤ total s.entries := by
        obtain ⟨pre, post, l⟩ := List.append_of_mem he
        rw [l, total_append, total_cons]; omega
      have := Nat.le_trans g.fits (Nat.sub_le _ _)
      have r := c.real
      unfold Real at r
      have nm : e.name = name.2 := congrArg Prod.snd k
      unfold Entry.size wordsFor room at *
      rw [nm] at v; omega
    unfold State.read; rw [this]; rfl

theorem table_reach (c : Sizes) {s : State} (h : LeanBoot.Reachable (table c).start (table c).step s) :
    LeanBoot.Reachable (model (room c.words)).start (model (room c.words)).step s := by
  induction h with
  | start e =>
    obtain ⟨earlier, rfl⟩ := e
    exact .start ((start_did _).1.state_eq c.real)
  | step call _ ih =>
    rw [table_step c (reach_good ih)]
    exact .step call ih

theorem table_kept (c : Sizes) : LeanBoot.Variables.Promise (table c) := by
  have k := model_kept (room c.words)
  have good : ∀ {s}, LeanBoot.Reachable (table c).start (table c).step s → Good (room c.words) s :=
    fun h => reach_good (table_reach c h)
  have eq : ∀ {s}, LeanBoot.Reachable (table c).start (table c).step s → ∀ call,
      (table c).step s call = (model (room c.words)).step s call := fun h => table_step c (good h)
  have rd : ∀ {s}, LeanBoot.Reachable (table c).start (table c).step s → ∀ name,
      (table c).read s name = (model (room c.words)).read s name := fun h => table_read c (good h)
  have rd' : ∀ {s}, LeanBoot.Reachable (table c).start (table c).step s → ∀ call name,
      (table c).read ((table c).step s call).1 name =
        (model (room c.words)).read ((model (room c.words)).step s call).1 name := fun h call name => by
    rw [rd (.step call h), eq h]
  exact {
    reads_last_write := fun s name value r done => by
      rw [rd' r]; exact k.reads_last_write s name value (table_reach c r) (eq r _ ▸ done)
    reads_append := fun s name value r ne done => by
      rw [rd' r, rd r]; exact k.reads_append s name value (table_reach c r) ne (eq r _ ▸ done)
    others_unchanged := fun s name other value r ne => by
      rw [rd' r, rd' r, rd r]; exact k.others_unchanged s name other value (table_reach c r) ne
    refused_unchanged := fun s call r no => by
      rw [eq r] at no ⊢; exact k.refused_unchanged s call (table_reach c r) no
    within_size := fun s names r hn => by
      have := k.within_size s names (table_reach c r) hn
      simp only [rd r]; exact this
    ends_at_exit := fun s => by
      refine ⟨fun ⟨earlier, h⟩ => ?_, fun name value r => ?_⟩
      · exact (k.ends_at_exit s).1 (h.trans ((start_did _).1.state_eq c.real))
      · rw [eq r, eq r]; exact (k.ends_at_exit s).2 name value (table_reach c r)
    exit_keeps_runtime := fun s name r h => by
      rw [rd' r, rd r, eq r]; exact k.exit_keeps_runtime s name (table_reach c r) h
    read_shows := fun s name r => by
      rw [rd r]; exact k.read_shows s name (table_reach c r)
    only_lasting_after := fun s call r h => by
      rw [eq r, eq r]; exact k.only_lasting_after s call (table_reach c r) h }

/-- The size that the firmware uses: 12,288 words for variables. All of them take at most 64 KiB, and
one takes at most 32 KiB. -/
def Sizes.firmware : Sizes := ⟨12320, by decide, by unfold Real; decide⟩

end LeanBoot.Core.Variables

-- SPDX-License-Identifier: MIT
import LeanBoot.MemoryMap.Refinement.Linked

/-!
# Memory map: lists of runs
-/

namespace LeanBoot.Spec.MemoryMap

open LeanBoot.MemoryMap

/-! ## Searching -/

theorem last_none {good : Run → Bool} {rs : List Run} (h : last good rs = none) :
    ∀ x ∈ rs, good x = false := last_some.last_none h

variable {pre post : List Run} {r new : Run}

end LeanBoot.Spec.MemoryMap

/-!
# Memory map: what each call of the specification does
-/

namespace LeanBoot.Spec.MemoryMap

open LeanBoot.MemoryMap

variable {room : Nat} {s s' : State} {i : Nat} {r new : Run} {reply : Reply}

/-- When there is room for two more runs and one more key, a change is not refused. -/
theorem change_room (h1 : s.key + 1 < 2 ^ 64) (h2 : s.runs.length + 2 ≤ room) :
    ∃ s', s.change room i r new reply = (s', reply) := by
  unfold State.change
  refine ⟨_, ite_eq_left ⟨h1, ?_⟩⟩
  have : (before r new).length ≤ 1 := by unfold before; split <;> simp
  have : (after r new).length ≤ 1 := by unfold after; split <;> simp
  omega

/-! ## Places -/

theorem grain_pos (k : Kind) : 0 < grain k := by rcases grain_cases k with h | h <;> omega

end LeanBoot.Spec.MemoryMap

/-!
# Memory map: the map a guest starts with

After every range of RAM was added and every range of the firmware's was taken, the map
covers exactly the RAM, and what is not free is exactly the RAM that was taken.
-/

namespace LeanBoot.Spec.MemoryMap

open LeanBoot.MemoryMap

variable {room : Nat} {s s' : State}

theorem paged_local : Local Run.Paged :=
  ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun h0 h _ _ _ h1 h2 => ⟨h.1, h1, h2, fun x => absurd h0 x⟩⟩

/-- Two runs that hold the same page are one. -/
theorem same_run (h : Ordered s.runs) {a b : Run} (ha : a ∈ s.runs) (hb : b ∈ s.runs) {p : Nat}
    (pa : a.first ≤ p ∧ p < a.stop) (pb : b.first ≤ p ∧ p < b.stop) : a = b := by
  obtain ⟨pre, post, e⟩ := List.append_of_mem ha
  rw [e] at h hb
  simp only [Ordered, List.pairwise_append, List.pairwise_cons, List.mem_cons,
    forall_eq_or_imp] at h
  obtain ⟨-, ⟨h1, -⟩, h2⟩ := h
  rcases List.mem_append.mp hb with hb | hb
  · have := (h2 b hb).1; omega
  · rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · have := h1 b hb; omega

theorem Changed.held {r new : Run} (c : Changed room s s' r new) {p : Nat}
    (h : new.first ≤ p ∧ p < new.stop) : r.first ≤ p ∧ p < r.stop := by
  have := c.within.first; have := c.within.stop; omega

/-- A change covers the same pages. -/
theorem Changed.covers {r new : Run} (c : Changed room s s' r new) (p : Nat) :
    s'.In (fun _ _ => True) p ↔ s.In (fun _ _ => True) p := by
  rw [c.in_]
  split
  next h => simp only [true_iff]; exact ⟨r, c.was, trivial, c.held h⟩
  next => rfl

/-! ## Taking a range -/

/-- What taking pages did. -/
structure Taken (room : Nat) (s s' : State) (first stop : Nat) : Prop where
  /-- The map is good. -/
  good : Good room s'
  /-- Nothing belongs to a program. -/
  quiet : Quiet s'
  /-- It covers what it did. -/
  covers : ∀ p, s'.In (fun _ _ => True) p ↔ s.In (fun _ _ => True) p
  /-- What was free and in the range is free no more, and nothing else changed. -/
  free : ∀ p, s'.In (fun _ o => o = .free) p ↔
    s.In (fun _ o => o = .free) p ∧ ¬ (first ≤ p ∧ p < stop)
  /-- Boot services go on. -/
  ended : s'.ended = s.ended

theorem takeDown_did {kind : Kind} (ha : askable kind = true) (hk' : kind.isRuntime = false)
    {first : Nat} (most : Nat) : ∀ {s : State} {stop : Nat}, Good room s → Quiet s →
    (takeDown room kind first most stop s).2 = .done →
      Taken room s (takeDown room kind first most stop s).1 first stop := by
  induction most with
  | zero => intro s stop _ _ x; cases x
  | succ most ih =>
    intro s stop h q
    unfold takeDown
    split
    next e =>
      refine fun _ => ⟨h, q, fun _ => Iff.rfl, fun p => ⟨fun x => ⟨x, fun y => ?_⟩, And.left⟩, rfl⟩
      obtain ⟨r, hr, o, p1, p2⟩ := x
      have := last_none e r hr
      simp [o] at this
      omega
    next i r e =>
      obtain ⟨pre, post, el, rfl, g, n⟩ := last_some e
      have hr : r ∈ s.runs := by rw [el]; simp
      simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at g
      obtain ⟨g1, g2, g3, g4⟩ := g
      have sr := h.sound r hr
      have := sr.full
      have low := sr.low
      have hs : r.stop = r.first + r.count := rfl
      have sound : Sound ⟨max r.first first, min r.stop stop - max r.first first, kind, .own, 0⟩ :=
        ⟨by simp only; omega, by simp only [Run.stop] at *; omega, .inr ha, by simp [askable_not_free ha], by simp, by simp,
          by simp, by simp, fun k => by rw [hk'] at k; cases k⟩
      simp only
      rcases change_did (reply := .done) h e sound
        ⟨by simp only; omega, by simp only [Run.stop] at *; omega, .inl (sr.plain (.inl g1))⟩
        (fun k => by rw [sr.free.mp g1] at k; cases k) with x | ⟨s', x, c⟩
      · rw [x]; intro x; cases x
      · rw [x]
        simp only
        intro x
        have t := ih c.good (c.quiet q (.inr rfl)) x
        refine ⟨t.good, t.quiet, fun p => (t.covers p).trans (c.covers p), fun p => ?_,
          t.ended.trans c.ended⟩
        rw [t.free, c.in_]
        have en : (⟨max r.first first, min r.stop stop - max r.first first, kind, .own, 0⟩ : Run).stop
            = min r.stop stop := by simp only [Run.stop] at *; omega
        rw [en]
        simp only
        split
        next y => constructor
                  · rintro ⟨x, -⟩; cases x
                  · rintro ⟨-, x⟩; omega
        next y =>
          constructor
          · rintro ⟨x, z⟩
            refine ⟨x, fun w => ?_⟩
            -- A free page above the run would be in a later one that the search passed over.
            obtain ⟨a, ha, o, p1, p2⟩ := x
            have ho := h.ordered
            rw [el] at ho ha
            obtain ⟨-, -, h3⟩ := List.pairwise_append.mp ho
            rcases List.mem_append.mp ha with ha | ha
            · have := h3 a ha r (by simp); omega
            · rcases List.mem_cons.mp ha with rfl | ha
              · omega
              · have := n a ha
                simp [o] at this
                omega
          · rintro ⟨x, z⟩
            exact ⟨x, by omega⟩

theorem take_did (h : Good room s) (q : Quiet s) (range : Span) (kind : Kind) :
    (take room s range kind).2 = .done → Taken room s (take room s range kind).1
      (around range).start ((around range).start + (around range).length) := by
  unfold take
  split
  case isFalse => intro x; cases x
  next c =>
    split
    next e =>
      intro _
      refine ⟨h, q, fun _ => Iff.rfl, fun p => ⟨fun x => ⟨x, ?_⟩, And.left⟩, rfl⟩
      simp only [around, e, ite_true]; omega
    next => exact takeDown_did c.1 (by simpa using c.2) _ h q

/-! ## The whole start -/

/-- The map after a start that was not refused. -/
structure Begun (room : Nat) (s : State) (rams takes : List Span) : Prop where
  /-- The map is good. -/
  good : Good room s
  /-- Nothing belongs to a program. -/
  quiet : Quiet s
  /-- It covers the RAM. -/
  covers : ∀ p, s.In (fun _ _ => True) p ↔ ∃ r ∈ rams, (inside r).Holds p
  /-- What is free is the RAM that nobody took. -/
  free : ∀ p, s.In (fun _ o => o = .free) p ↔
    (∃ r ∈ rams, (inside r).Holds p) ∧ ¬ ∃ t ∈ takes, (around t).Holds p
  /-- Boot services have not ended. -/
  ended : s.ended = false

theorem fold_refused {α : Type} (f : State × Reply → α → State × Reply)
    (hf : ∀ x a, x.2 ≠ .done → f x a = x) (l : List α) :
    ∀ {x : State × Reply}, (l.foldl f x).2 = .done → x.2 = .done := by
  induction l with
  | nil => exact fun h => h
  | cons a l ih =>
    intro x h
    have := ih h
    exact Classical.byContradiction fun y => by rw [hf x a y] at this; exact y this

theorem setUp_did (rams : List Span) (takes : List (Span × Kind))
    (h : (setUp (add room) (take room) rams takes).2 = .done) :
    Begun room (setUp (add room) (take room) rams takes).1 rams (takes.map (·.1)) := by
  unfold setUp at *
  have h1 := fold_refused _ (fun x a y => ite_eq_right y) _ h
  -- All of the RAM.
  have rams_ : ∀ (l done_ : List Span) (x : State × Reply),
      (l.foldl (fun x range => if x.2 = .done then add room x.1 range else x) x).2 = .done →
      Begun room x.1 done_ [] → Begun room
        (l.foldl (fun x range => if x.2 = .done then add room x.1 range else x) x).1
        (done_ ++ l) [] := by
    intro l
    induction l with
    | nil => intro d x _ b; simpa using b
    | cons a l ih =>
      intro d x hx b
      have x0 : x.2 = .done := fold_refused _ (fun x a y => ite_eq_right y) (a :: l) hx
      simp only [List.foldl_cons, ite_eq_left x0] at hx ⊢
      have x1 := fold_refused _ (fun x a y => ite_eq_right y) l hx
      have t := add_did b.good b.quiet a x1
      have := ih (d ++ [a]) _ hx ⟨t.good, t.quiet, fun p => ?_, fun p => ?_, t.ended.trans b.ended⟩
      · simpa using this
      · rw [t.in_, b.covers]; simp [or_and_right, exists_or, or_comm]
      · rw [t.in_, b.free]; simp [or_and_right, exists_or, or_comm]
  have b0 := rams_ rams [] (fresh, .done) h1
    ⟨⟨by simp [fresh], by simp [fresh, Ordered], trivial, by simp [fresh], by simp [fresh]⟩,
      by simp [Quiet, fresh], by simp [State.In, fresh], by simp [State.In, fresh], rfl⟩
  rw [List.nil_append] at b0
  -- All that the firmware takes.
  have takes_ : ∀ (l : List (Span × Kind)) (done_ : List Span) (x : State × Reply),
      (l.foldl (fun x t => if x.2 = .done then take room x.1 t.1 t.2 else x) x).2 = .done →
      Begun room x.1 rams done_ → Begun room
        (l.foldl (fun x t => if x.2 = .done then take room x.1 t.1 t.2 else x) x).1
        rams (done_ ++ l.map (·.1)) := by
    intro l
    induction l with
    | nil => intro d x _ b; simpa using b
    | cons a l ih =>
      intro d x hx b
      have x0 : x.2 = .done := fold_refused _ (fun x a y => ite_eq_right y) (a :: l) hx
      simp only [List.foldl_cons, ite_eq_left x0] at hx ⊢
      have x1 := fold_refused _ (fun x a y => ite_eq_right y) l hx
      have t := take_did b.good b.quiet a.1 a.2 x1
      have := ih (d ++ [a.1]) _ hx ⟨t.good, t.quiet, fun p => (t.covers p).trans (b.covers p),
        fun p => ?_, t.ended.trans b.ended⟩
      · simpa using this
      · rw [t.free, b.free]
        simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
          not_or, Span.Holds, and_assoc]
  exact takes_ takes [] _ h b0

end LeanBoot.Spec.MemoryMap

/-!
# Memory map: the specification keeps the promises

`model` is the specification as a machine. `model_kept` proves every promise of
`LeanBoot.MemoryMap.Promise` for it, so they can all hold together.
-/

namespace LeanBoot.Spec.MemoryMap

open LeanBoot.MemoryMap

variable {room : Nat} {s s' : State}

/-! ## The machine -/

/-- A program can make this call: its numbers have 64 bits. -/
def Fits : Call → Prop
  | .allocatePages kind .any count => KindFits kind ∧ count < 2 ^ 64
  | .allocatePages kind (.below address) count
  | .allocatePages kind (.exactly address) count =>
    KindFits kind ∧ address < 2 ^ 64 ∧ count < 2 ^ 64
  | .freePages address count => address < 2 ^ 64 ∧ count < 2 ^ 64
  | .allocatePool kind bytes => KindFits kind ∧ bytes < 2 ^ 64
  | .freePool address => address < 2 ^ 64
  | .exit key => key < 2 ^ 64

instance (kind : Kind) : Decidable (KindFits kind) := by unfold KindFits; split <;> infer_instance

instance (call : Call) : Decidable (Fits call) := by unfold Fits; split <;> infer_instance

/-- How the memory services start: every range of RAM the device tree gives was added, and
then every range that no program may have was taken, and nothing was refused. -/
def Starts (setUp : List Span → List (Span × Kind) → State × Reply) (mem : Memory) (s : State) :
    Prop :=
  ∃ rams takes, setUp rams takes = (s, .done) ∧ mem.ram = rams.map inside ∧
    ∀ p, (∃ r ∈ mem.own, r.Holds p) ↔
      (∃ r ∈ mem.ram, r.Holds p) ∧ ∃ t ∈ takes, (around t.1).Holds p

/-- The memory services as the specification says they are. -/
def model (room : Nat) : Machine where
  State := State
  start := Starts (setUp (add room) (take room))
  step s call := if Fits call then step room s call else s.misfit
  map := State.map
  key := State.key
  ended := State.ended
  paged := State.Paged
  blocks := State.blocks
  pool := State.Pool
  capacity := room

/-! ## The map and the runs -/

theorem shows_iff (kind : Kind) (p : Nat) :
    Shows s.map kind p ↔ s.In (fun k _ => k = kind) p := by
  simp only [Shows, State.map, State.In, List.mem_map, Span.Holds, Run.stop, Run.entry]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, h⟩; exact ⟨r, hr, h⟩
  · rintro ⟨r, hr, h⟩; exact ⟨_, ⟨r, hr, rfl⟩, h⟩

theorem free_iff (h : Good room s) (p : Nat) :
    Free s.map p ↔ s.In (fun _ o => o = .free) p := by
  refine (shows_iff .free p).trans ⟨?_, ?_⟩ <;> rintro ⟨r, hr, k, hp⟩
  · exact ⟨r, hr, (h.sound r hr).free.mpr k, hp⟩
  · exact ⟨r, hr, (h.sound r hr).free.mp k, hp⟩

theorem covered_iff (p : Nat) :
    (∃ e ∈ s.map, e.pages.Holds p) ↔ s.In (fun _ _ => True) p := by
  simp only [State.map, State.In, List.mem_map, Span.Holds, Run.stop, Run.entry, true_and]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, h⟩; exact ⟨r, hr, h⟩
  · rintro ⟨r, hr, h⟩; exact ⟨_, ⟨r, hr, rfl⟩, h⟩

theorem pool_iff (p : Nat) : s.Pool p ↔ s.In (fun _ o => o = .block) p := Iff.rfl

theorem mem_blocks {b : Span} :
    b ∈ s.blocks ↔ ∃ r ∈ s.runs, r.owner = .block ∧ b = ⟨4096 * r.first, r.asked⟩ := by
  simp only [State.blocks, List.mem_filterMap, Run.block?]
  constructor
  · rintro ⟨r, hr, e⟩
    split at e
    next o => exact ⟨r, hr, o, (Option.some.inj e).symm⟩
    next => cases e
  · rintro ⟨r, hr, o, rfl⟩; exact ⟨r, hr, ite_eq_left o⟩

theorem only_owner (h : Good room s) {r : Run} (hr : r ∈ s.runs) {p : Nat}
    (hp : r.first ≤ p ∧ p < r.stop) {Q : Kind → Owner → Prop} (q : s.In Q p) :
    Q r.kind r.owner := by
  obtain ⟨r', hr', q, hp'⟩ := q
  exact same_run h.ordered hr hr' hp hp' ▸ q

/-- A byte that is handed out is in a run of a program's. -/
theorem live_in (h : Good room s) {x : Nat} (l : (model room).Live s x) :
    s.In (fun _ o => o = .pages ∨ o = .block) (x / 4096) := by
  rcases l with ⟨r, hr, o, h1, h2, -⟩ | ⟨b, hb, h1, h2⟩
  · exact ⟨r, hr, .inl o, h1, h2⟩
  · obtain ⟨r, hr, o, rfl⟩ := mem_blocks.mp hb
    have := ((h.sound r hr).block o).2.1
    simp only at h1 h2
    exact ⟨r, hr, .inr o, by simp only [Run.stop]; omega⟩

/-! ## One call -/

theorem model_did (h : Good room s) (call : Call) :
    Did room s call ((model room).step s call).1 ((model room).step s call).2 := by
  show Did room s call (ite _ _ _ : State × Reply).1 (ite _ _ _ : State × Reply).2
  split
  · exact step_did h call
  · exact .refused _ (by cases s.ended <;> simp)

theorem Did.good {call : Call} {reply : Reply} (h : Good room s)
    (d : Did room s call s' reply) : Good room s' := by
  cases d with
  | refused => exact h
  | pages _ _ _ _ _ _ _ _ g => obtain ⟨r, -, c⟩ := g.changed; exact c.good
  | block _ _ _ _ _ _ g => obtain ⟨r, -, c⟩ := g.changed; exact c.good
  | freePages _ _ _ _ _ _ _ _ _ _ c => exact c.good
  | freePool _ _ _ _ _ c => exact c.good
  | exit => exact ⟨h.sound, h.ordered, h.neat, h.fits, h.key⟩

/-- A call does nothing to the map, or is one change to a run that is not the firmware's. -/
theorem Did.cases {call : Call} {reply : Reply} (d : Did room s call s' reply) :
    s'.runs = s.runs ∧ s'.key = s.key ∨
      ∃ r new, r.owner ≠ .own ∧ Changed room s s' r new := by
  cases d with
  | refused => exact .inl ⟨rfl, rfl⟩
  | pages _ _ _ _ _ _ _ _ g =>
    obtain ⟨r, o, c⟩ := g.changed; exact .inr ⟨r, _, by simp [o], c⟩
  | block _ _ _ _ _ _ g =>
    obtain ⟨r, o, c⟩ := g.changed; exact .inr ⟨r, _, by simp [o], c⟩
  | freePages _ _ _ r _ _ _ _ o _ c => exact .inr ⟨r, _, by simp [o], c⟩
  | freePool r _ _ _ o c => exact .inr ⟨r, _, by simp [o], c⟩
  | exit => exact .inl ⟨rfl, rfl⟩

theorem Did.covers {call : Call} {reply : Reply} (d : Did room s call s' reply) (p : Nat) :
    s'.In (fun _ _ => True) p ↔ s.In (fun _ _ => True) p := by
  rcases d.cases with ⟨e, -⟩ | ⟨r, new, -, c⟩
  · simp only [State.In, e]
  · exact c.covers p

/-- The firmware's own pages stay as they are. -/
theorem Did.own {call : Call} {reply : Reply} (h : Good room s) (d : Did room s call s' reply)
    {Q : Kind → Owner → Prop} {p : Nat} (o : s.In (fun _ o => o = .own) p) (q : s.In Q p) :
    s'.In Q p := by
  rcases d.cases with ⟨e, -⟩ | ⟨r, new, no, c⟩
  · simpa only [State.In, e] using q
  · rw [c.in_, ite_eq_right fun x => no (only_owner h c.was (c.held x) o)]; exact q

/-! ## After any calls -/

/-- What is true after any calls. -/
structure Always (room : Nat) (mem : Memory) (s : State) : Prop where
  /-- The map is good. -/
  good : Good room s
  /-- It covers the RAM. -/
  covers : ∀ p, s.In (fun _ _ => True) p ↔ ∃ r ∈ mem.ram, r.Holds p
  /-- The firmware's pages are its own. -/
  own : ∀ p, (∃ r ∈ mem.own, r.Holds p) → s.In (fun _ o => o = .own) p

theorem starts_begun {mem : Memory} (h : (model room).start mem s) :
    Good room s ∧ Quiet s ∧ s.ended = false ∧
    (∀ p, s.In (fun _ _ => True) p ↔ ∃ r ∈ mem.ram, r.Holds p) ∧
    ∀ p, (∃ r ∈ mem.own, r.Holds p) ↔
      (∃ r ∈ mem.ram, r.Holds p) ∧ ¬ s.In (fun _ o => o = .free) p := by
  obtain ⟨rams, takes, e, hr, ho⟩ := h
  have b := setUp_did (room := room) rams takes (by rw [e])
  rw [e] at b
  have ram : ∀ p, (∃ r ∈ mem.ram, r.Holds p) ↔ ∃ r ∈ rams, (inside r).Holds p := by
    intro p; rw [hr]; simp only [List.mem_map]
    exact ⟨fun ⟨_, ⟨r, h, e⟩, x⟩ => ⟨r, h, e ▸ x⟩, fun ⟨r, h, x⟩ => ⟨_, ⟨r, h, rfl⟩, x⟩⟩
  refine ⟨b.good, b.quiet, b.ended, fun p => (b.covers p).trans (ram p).symm, fun p => ?_⟩
  rw [ho, b.free, ram]
  simp only [List.mem_map, not_and, Classical.not_not, and_congr_right_iff]
  intro x
  constructor
  · rintro ⟨t, ht, hp⟩ -; exact ⟨_, ⟨t, ht, rfl⟩, hp⟩
  · intro y; obtain ⟨_, ⟨t, ht, rfl⟩, hp⟩ := y x; exact ⟨t, ht, hp⟩

theorem always {mem : Memory}
    (h : Reachable ((model room).start mem) (model room).step s) : Always room mem s := by
  induction h with
  | start h =>
    obtain ⟨g, q, -, c, o⟩ := starts_begun h
    refine ⟨g, c, fun p x => ?_⟩
    obtain ⟨x1, x2⟩ := (o p).mp x
    obtain ⟨r, hr, -, hp⟩ := (c p).mpr x1
    exact ⟨r, hr, (q r hr).resolve_left fun f => x2 ⟨r, hr, f, hp⟩, hp⟩
  | step call _ ih =>
    have d := model_did ih.good call
    exact ⟨d.good ih.good, fun p => (d.covers p).trans (ih.covers p),
      fun p x => d.own ih.good (ih.own p x) (ih.own p x)⟩

/-! ## The promises about one call -/

theorem pages_of (first : Nat) (kind : Kind) (count p : Nat) :
    (⟨first, up count (grain kind), kind, .pages, if grain kind = 1 then 0 else count⟩ : Run).Paged p ↔
      first ≤ p ∧ p < first + count := by
  have u := (up_right (n := count) (grain_cases kind)).1
  have u1 : grain kind = 1 → up count (grain kind) = count := by
    intro g; rw [g]; simp [up]
  have u0 : count = 0 → up count (grain kind) = 0 := by
    rintro rfl; rcases grain_cases kind with g | g <;> rw [g] <;> rfl
  simp only [Run.Paged, Run.stop, true_and]
  split
  next g => rw [u1 g]; simp
  next => omega

theorem handed_right {call : Call} {a : Nat}
    (d : Did room s call s' (.block a)) : a ≠ 0 ∧ 0 < call.wants ∧
      (∀ x, Span.Holds ⟨a, call.wants⟩ x → s.In (fun _ o => o = .free) (x / 4096)) ∧
      a % 4096 = 0 ∧ ∀ kind, call.kind = some kind →
        ∀ x, Span.Holds ⟨a, call.wants⟩ x → s'.In (fun k _ => k = kind) (x / 4096) := by
  generalize hy : Reply.block a = reply at d
  cases d with
  | refused | freePages | freePool | exit => cases hy
  | pages kind place count first _ e live some_ g p =>
    cases hy; subst e
    obtain ⟨r, o, c⟩ := g.changed
    have u := (up_right (n := count) (grain_cases kind)).1
    have in_ : ∀ x, Span.Holds ⟨4096 * first, 4096 * count⟩ x →
        first ≤ x / 4096 ∧ x / 4096 < first + up count (grain kind) := fun x hx => by
      simp only [Span.Holds] at hx; omega
    have := g.later
    refine ⟨by simp only at this; omega, by simp only [Call.wants]; omega, fun x hx => ?_,
      by omega, fun k hk x hx => ?_⟩
    · exact ⟨r, c.was, o, c.held (in_ x hx)⟩
    · cases hk; rw [c.in_]; exact (ite_eq_left (in_ x hx)).mpr rfl
  | block kind bytes first _ e live g =>
    cases hy; subst e
    obtain ⟨r, o, c⟩ := g.changed
    have u := (up_right (n := (max bytes 1 - 1) / 4096 + 1) (grain_cases kind)).1
    have in_ : ∀ x, Span.Holds ⟨4096 * first, max bytes 1⟩ x →
        first ≤ x / 4096 ∧ x / 4096 < first + up ((max bytes 1 - 1) / 4096 + 1) (grain kind) :=
      fun x hx => by simp only [Span.Holds] at hx; omega
    have := g.later
    refine ⟨by simp only at this; omega, by simp only [Call.wants]; omega, fun x hx => ?_,
      by omega, fun k hk x hx => ?_⟩
    · exact ⟨r, c.was, o, c.held (in_ x hx)⟩
    · cases hk; rw [c.in_]; exact (ite_eq_left (in_ x hx)).mpr rfl

theorem Changed.paged {r new : Run} (c : Changed room s s' r new) (p : Nat) :
    s'.Paged p ↔ if new.first ≤ p ∧ p < new.stop then new.Paged p else s.Paged p :=
  c.at_ paged_local p

theorem not_paged (h : Good room s) {r : Run} (hr : r ∈ s.runs) (o : r.owner ≠ .pages) {p : Nat}
    (hp : r.first ≤ p ∧ p < r.stop) : ¬ s.Paged p := by
  rintro ⟨r', hr', o', h1, h2, -⟩
  cases same_run h.ordered hr hr' hp ⟨h1, h2⟩
  exact o o'

theorem hands_over_right (h : Good room s) {call : Call} {reply : Reply}
    (d : Did room s call s' reply) : (model room).HandsOver s s' call reply := by
  cases d with
  | refused => cases call <;> exact ⟨.refl _, fun _ => Iff.rfl⟩
  | exit e => subst e; exact ⟨.refl _, fun _ => Iff.rfl⟩
  | pages kind place count first _ e live some_ g =>
    subst e
    obtain ⟨r, o, c⟩ := g.changed
    obtain ⟨pre, post, b1, b2⟩ := c.blocks
    constructor
    · show s'.blocks.Perm s.blocks
      rw [b1, b2]; simp [Run.block?, o]
    · intro p
      show s'.Paged p ↔ s.Paged p ∨ _
      have e : s'.Paged p ↔ if first ≤ p ∧ p < first + up count (grain kind) then
          first ≤ p ∧ p < first + count else s.Paged p := by
        have := c.paged p; rw [pages_of] at this; exact this
      rw [e, Nat.mul_div_cancel_left _ (by decide)]
      simp only [Span.Holds]
      have u := (up_right (n := count) (grain_cases kind)).1
      split
      next x =>
        have := not_paged h c.was (by simp [o]) (c.held x)
        simp [this]
      next x =>
        constructor
        · exact .inl
        · rintro (y | y)
          · exact y
          · omega
  | block kind bytes first _ e live g =>
    subst e
    obtain ⟨r, o, c⟩ := g.changed
    obtain ⟨pre, post, b1, b2⟩ := c.blocks
    constructor
    · show s'.blocks.Perm (_ :: s.blocks)
      rw [b1, b2]; simp [Run.block?, o]
    · intro p
      show s'.Paged p ↔ s.Paged p
      rw [c.paged]
      split
      next x =>
        have := not_paged h c.was (by simp [o]) (c.held x)
        simp [this, Run.Paged]
      next => rfl
  | freePages first count pages r _ e live some_ mine all c =>
    subst e
    obtain ⟨pre, post, b1, b2⟩ := c.blocks
    have w1 := c.within.first
    have w2 := c.within.stop
    simp only [Run.stop] at w1 w2
    refine ⟨by omega, some_, fun p hp => ?_, ?_, fun p => ?_⟩
    · simp only [Span.Holds] at hp
      refine ⟨r, c.was, mine, ?_⟩
      simp only [Run.stop]
      rcases all with x | x <;> omega
    · show s'.blocks.Perm s.blocks
      rw [b1, b2]; simp [Run.block?, mine]
    · show s'.Paged p ↔ s.Paged p ∧ _
      rw [c.paged, Nat.mul_div_cancel_left _ (by decide)]
      simp only [Span.Holds]
      split
      next x =>
        replace x : first ≤ p ∧ p < first + pages := x
        have : ¬ Run.Paged ⟨first, pages, .free, .free, 0⟩ p := by simp [Run.Paged]
        simp only [this, false_iff, not_and]
        rintro ⟨r', hr', q⟩
        cases same_run h.ordered c.was hr' (by simp only [Run.stop]; omega) ⟨q.2.1, q.2.2.1⟩
        have := q.2.2.2
        rcases all with y | y <;> omega
      next x =>
        replace x : ¬ (first ≤ p ∧ p < first + pages) := x
        refine ⟨fun y => ⟨y, ?_⟩, And.left⟩
        rcases all with y | y <;> omega
  | freePool r _ e live mine c =>
    subst e
    obtain ⟨pre, post, b1, b2⟩ := c.blocks
    refine ⟨⟨r.asked, ?_⟩, fun p => ?_⟩
    · show s.blocks.Perm (_ :: s'.blocks)
      rw [b1, b2]; simp [Run.block?, mine]
    · show s'.Paged p ↔ s.Paged p
      rw [c.paged]
      split
      next x =>
        have := not_paged h c.was (by simp [mine]) (c.held x)
        simp [this, Run.Paged]
      next => rfl

/-- A byte that stays handed out is in a page that the call left alone. -/
theorem live_stays (h : Good room s) {call : Call} {reply : Reply} (d : Did room s call s' reply)
    {x : Nat} (l : (model room).Live s x) (l' : (model room).Live s' x)
    {Q : Kind → Owner → Prop} (q : s.In Q (x / 4096)) : s'.In Q (x / 4096) := by
  have lo := live_in h l
  have lo' := live_in (d.good h) l'
  -- If the page changed, it was free before or is free now.
  have : ∀ {r new : Run}, Changed room s s' r new → r.owner = .free ∨ new.owner = .free →
      s'.In Q (x / 4096) := fun {r new} c f => by
    rw [c.in_] at lo' ⊢
    split
    next y =>
      rw [ite_eq_left y] at lo'
      have := only_owner h c.was (c.held y) lo
      rcases f with f | f <;> simp [f] at this lo'
    next => exact q
  cases d with
  | refused => exact q
  | pages _ _ _ _ _ _ _ _ g => obtain ⟨r, o, c⟩ := g.changed; exact this c (.inl o)
  | block _ _ _ _ _ _ g => obtain ⟨r, o, c⟩ := g.changed; exact this c (.inl o)
  | freePages _ _ _ _ _ _ _ _ _ _ c => exact this c (.inr rfl)
  | freePool _ _ _ _ _ c => exact this c (.inr rfl)
  | exit => exact q

/-! ## Finding what is there -/

/-- Free pages that lie together are in one run. -/
theorem free_together : ∀ {rs : List Run}, Ordered rs → Neat rs → (∀ r ∈ rs, Sound r) →
    ∀ {first count : Nat}, 0 < count →
    (∀ p, first ≤ p → p < first + count →
      ∃ r ∈ rs, r.owner = .free ∧ r.first ≤ p ∧ p < r.stop) →
    ∃ r ∈ rs, r.owner = .free ∧ r.first ≤ first ∧ first + count ≤ r.stop := by
  intro rs
  induction rs with
  | nil => intro _ _ _ first count hc h; obtain ⟨r, hr, -⟩ := h first (by omega) (by omega); cases hr
  | cons a rs ih =>
    intro ho hn hs first count hc h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp ho
    have later := @ih h2 (by cases rs with | nil => trivial | cons => exact hn.2)
      (fun r hr => hs r (by simp [hr])) first count
    by_cases c : ∃ p, first ≤ p ∧ p < first + count ∧ a.owner = .free ∧ a.first ≤ p ∧ p < a.stop
    · obtain ⟨p, p1, p2, o, p3, p4⟩ := c
      refine ⟨a, by simp, o, ?_, ?_⟩
      · -- Nothing before `a` is in the map.
        refine Nat.le_of_not_lt fun x => ?_
        obtain ⟨r, hr, -, q1, q2⟩ := h first (by omega) (by omega)
        rcases List.mem_cons.mp hr with rfl | hr
        · omega
        · have := h1 r hr
          simp only [Run.stop] at *; omega
      · refine Nat.le_of_not_lt fun x => ?_
        -- The page after `a` is in the next run, which would have joined it.
        obtain ⟨r, hr, o', q1, q2⟩ := h a.stop (by omega) x
        rcases List.mem_cons.mp hr with rfl | hr
        · omega
        · cases rs with
          | nil => cases hr
          | cons b rs =>
            have hb := h1 b (by simp)
            have sa := hs a (by simp)
            have : r = b := by
              rcases List.mem_cons.mp hr with rfl | hr
              · rfl
              · have := (List.pairwise_cons.mp h2).1 r hr
                have := (hs b (by simp)).full
                simp only [Run.stop] at *; omega
            subst this
            have sb := hs r (by simp)
            exact hn.1 ⟨by omega, (sa.free.mp o).trans (sb.free.mp o').symm, o.trans o'.symm,
              sa.plain (.inl o), sb.plain (.inl o')⟩
    · obtain ⟨r, hr, x⟩ := later hc fun p p1 p2 => by
        obtain ⟨r, hr, o, q⟩ := h p p1 p2
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd ⟨p, p1, p2, o, q⟩ c
        · exact ⟨r, hr, o, q⟩
      exact ⟨r, by simp [hr], x⟩

theorem gives (h : Good room s) (live : s.ended = false) {kind : Kind} {first count : Nat}
    (hk : kind = .loaderCode ∨ kind = .loaderData) (hc : 0 < count) (hf : 0 < first)
    (free : ∀ p, Span.Holds ⟨first, count⟩ p → Free s.map p)
    (h1 : s.map.length + 2 ≤ room) (h2 : s.key + 1 < 2 ^ 64) :
    ∃ a, ((model room).step s (.allocatePages kind .any count)).2 = .block a := by
  obtain ⟨r, hr, o, r1, r2⟩ := free_together h.ordered h.neat h.sound hc fun p p1 p2 =>
    (free_iff h p).mp (free p ⟨p1, p2⟩)
  have low := (h.sound r hr).low
  have full := (h.sound r hr).full
  simp only [Run.stop] at r1 r2 low
  have fits : Fits (.allocatePages kind .any count) := by
    refine ⟨by rcases hk with rfl | rfl <;> trivial, ?_⟩
    simp only [pageLimit] at low; omega
  have g : grain kind = 1 := by rcases hk with rfl | rfl <;> rfl
  have a : askable kind = true := by rcases hk with rfl | rfl <;> rfl
  show ∃ a, (ite _ _ _ : State × Reply).2 = _
  rw [ite_eq_left fits]
  unfold step
  simp only [live, a, Nat.pos_iff_ne_zero.mp hc, g, ite_true, Bool.false_eq_true, ite_false,
    ne_eq, not_false_eq_true, and_self]
  have u1 : up count 1 = count := by simp [up]
  unfold State.give
  simp only [g, u1]
  split
  next e =>
    have := last_none e r hr
    have ne : spot .any r count 1 ≠ 0 := by
      simp only [spot, spot.under, Nat.div_one, Nat.mul_one, Run.stop]
      rw [ite_eq_left (by omega)]; omega
    simp [o, ne] at this
  next i r' e =>
    obtain ⟨s', e⟩ := change_room (s := s) (i := i) (r := r')
      (new := ⟨spot .any r' count 1, count, kind, .pages, 0⟩)
      (reply := .block (4096 * spot .any r' count 1)) h2 (by simpa [State.map] using h1)
    rw [e]; exact ⟨_, rfl⟩

/-! ## The 64 KiB rule -/

theorem frame_rule_right (h : Good room s) : FrameRule s.map := by
  intro e he e' he' p p' hp hp' same
  simp only [State.map, List.mem_map] at he he'
  obtain ⟨r, hr, rfl⟩ := he
  obtain ⟨r', hr', rfl⟩ := he'
  simp only [Run.entry, Span.Holds] at *
  -- A run of runtime memory has the whole frame.
  have all : ∀ {a b : Run}, a ∈ s.runs → b ∈ s.runs → ∀ {q q' : Nat}, a.first ≤ q →
      q < a.first + a.count → b.first ≤ q' → q' < b.first + b.count → q / 16 = q' / 16 →
      a.kind.isRuntime = true → a = b := fun {a b} ha hb {q q'} a1 a2 b1 b2 e k => by
    have := (h.sound a ha).frames k
    exact same_run h.ordered ha hb (p := q') (by simp only [Run.stop]; omega) ⟨b1, b2⟩
  constructor
  · intro _
    by_cases k : r.kind.isRuntime = true
    · rw [all hr hr' hp.1 hp.2 hp'.1 hp'.2 same k]
    · by_cases k' : r'.kind.isRuntime = true
      · rw [all hr' hr hp'.1 hp'.2 hp.1 hp.2 same.symm k']
      · simp [attributes, k, k']
  · intro k; rw [all hr hr' hp.1 hp.2 hp'.1 hp'.2 same k]

/-! ## All of them -/

theorem model_kept (room : Nat) : Promise (model room) where
  starts_empty mem s h := by
    obtain ⟨g, q, e, c, o⟩ := starts_begun h
    refine ⟨e, ?_, fun p => ⟨?_, ?_⟩, fun p => ?_⟩
    · refine List.eq_nil_iff_forall_not_mem.mpr fun b hb => ?_
      obtain ⟨r, hr, o, -⟩ := mem_blocks.mp hb
      have := q r hr; simp [o] at this
    · rintro ⟨r, hr, o, -⟩; have := q r hr; simp [o] at this
    · rintro ⟨r, hr, o, -⟩; have := q r hr; simp [o] at this
    · exact (o p).trans (and_congr_right fun _ => not_congr (free_iff g p).symm)
  own_kept mem s p h o := by
    have a := always h
    have o := a.own p o
    obtain ⟨r, hr, ro, hp⟩ := o
    refine ⟨fun f => ?_, fun f => ?_, fun call kind k => ?_⟩
    · have := only_owner a.good hr hp ((free_iff a.good p).mp f); simp [ro] at this
    · have := only_owner a.good hr hp ((pool_iff p).mp f); simp [ro] at this
    · exact (shows_iff kind p).mpr
        ((model_did a.good call).own a.good ⟨r, hr, ro, hp⟩ ((shows_iff kind p).mp k))
  fits mem s h := by
    show (s.runs.map Run.entry).length ≤ room
    rw [List.length_map]; exact (always h).good.fits
  entries_apart mem s h := by
    have g := (always h).good
    constructor
    · exact List.pairwise_map.mpr (g.ordered.imp fun x => .inl x)
    · intro e he
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
      exact (g.sound r hr).full
  covers_ram mem s h p := (covered_iff p).trans ((always h).covers p)
  handed_out_once mem s call a h e := by
    have g := (always h).good
    have d := model_did g call
    rw [e] at d
    obtain ⟨h1, h2, h3, -⟩ := handed_right d
    refine ⟨h1, h2, fun x hx => ⟨fun l => ?_, .inl ((free_iff g _).mpr (h3 x hx))⟩⟩
    obtain ⟨r, hr, o, hp⟩ := h3 x hx
    have := only_owner g hr hp (live_in g l)
    simp [o] at this
  hands_over mem s call h := by
    have g := (always h).good
    exact hands_over_right g (model_did g call)
  pool_from_free mem s call p h x := by
    have g := (always h).good
    have d := model_did g call
    have same : ∀ {r new : Run}, Changed room s ((model room).step s call).1 r new →
        r.owner = .free ∨ new.owner = .free → s.Pool p ∨ Free s.map p := fun {r new} c f => by
      have x := (pool_iff p).mp x
      rw [c.in_] at x
      split at x
      next y =>
        rcases f with f | f
        · exact .inr ((free_iff g p).mpr ⟨r, c.was, f, c.held y⟩)
        · simp [f] at x
      next => exact .inl x
    generalize ((model room).step s call).1 = s' at *
    generalize ((model room).step s call).2 = reply at *
    cases d with
    | refused => exact .inl x
    | pages _ _ _ _ _ _ _ _ g => obtain ⟨r, o, c⟩ := g.changed; exact same c (.inl o)
    | block _ _ _ _ _ _ g => obtain ⟨r, o, c⟩ := g.changed; exact same c (.inl o)
    | freePages _ _ _ _ _ _ _ _ _ _ c => exact same c (.inr rfl)
    | freePool _ _ _ _ _ c => exact same c (.inr rfl)
    | exit => exact .inl x
  kind_right mem s call h := by
    have g := (always h).good
    have d := model_did g call
    refine ⟨fun a kind e k x hx => ?_, fun x kind l l' k => ?_⟩
    · rw [e] at d
      exact (shows_iff kind _).mpr ((handed_right d).2.2.2.2 kind k x hx)
    · exact (shows_iff kind _).mpr (live_stays g d l l' ((shows_iff kind _).mp k))
  placed mem s kind count a limit h := by
    have g := (always h).good
    constructor <;> intro e
    · have d := model_did g (.allocatePages kind (.exactly limit) count)
      rw [e] at d
      generalize hy : Reply.block a = reply at d
      generalize ((model room).step s _).1 = s' at d
      cases d with
      | refused | freePages | freePool | exit => cases hy
      | pages _ _ _ _ _ x _ _ _ p => cases hy; cases x; exact p
      | block _ _ _ _ x => cases x
    · have d := model_did g (.allocatePages kind (.below limit) count)
      rw [e] at d
      generalize hy : Reply.block a = reply at d
      generalize ((model room).step s _).1 = s' at d
      cases d with
      | refused | freePages | freePool | exit => cases hy
      | pages _ _ _ _ _ x _ _ _ p =>
        cases hy; cases x
        have := (up_right (n := count) (grain_cases kind)).1
        simp only [Wanted] at p; omega
      | block _ _ _ _ x => cases x
  live_not_free mem s h x l f := by
    have g := (always h).good
    obtain ⟨r, hr, o, hp⟩ := (free_iff g _).mp f
    have := only_owner g hr hp (live_in g l)
    simp [o] at this
  aligned mem s call a h e := by
    have g := (always h).good
    have d := model_did g call
    rw [e] at d
    have := (handed_right d).2.2.2.1
    exact ⟨by omega, fun _ _ _ _ => this⟩
  stale_key mem s key h live ne := by
    have live : s.ended = false := live
    have ne : key ≠ s.key := ne
    by_cases fits : Fits (.exit key)
    · exact (ite_eq_left fits).trans (by simp [step, live, ne]; rfl)
    · exact (ite_eq_right fits).trans (by simp [State.misfit, live]; rfl)
  ends_at_exit mem s call h := by
    have g := (always h).good
    have d := model_did g call
    show ((model room).step s call).1.ended = true ↔ s.ended = true ∨ _
    generalize ((model room).step s call).1 = s' at *
    generalize ((model room).step s call).2 = reply at *
    cases d with
    | refused => simp
    | pages _ _ _ _ _ e _ _ g => obtain ⟨r, o, c⟩ := g.changed; simp [c.ended]
    | block _ _ _ _ e _ g => obtain ⟨r, o, c⟩ := g.changed; simp [c.ended]
    | freePages _ _ _ _ _ e _ _ _ _ c => simp [c.ended, e]
    | freePool _ _ e _ _ c => simp [c.ended, e]
    | exit e => simp [e]
  ended_refuses mem s call h := by
    constructor
    · intro e
      have e : s.ended = true := e
      by_cases fits : Fits call
      · exact (ite_eq_left fits).trans (by simp [step, e]; rfl)
      · exact (ite_eq_right fits).trans (by simp [State.misfit, e]; rfl)
    · intro e
      have e : s.ended = false := e
      have d := model_did (always h).good call
      generalize ((model room).step s call).1 = s' at *
      generalize ((model room).step s call).2 = reply at *
      cases d with
      | refused why w => intro x; cases x; simp [e] at w
      | _ => simp
  keys_grow mem s call h := by
    have d := model_did (always h).good call
    show s.key ≤ ((model room).step s call).1.key ∧ (((model room).step s call).1.map ≠ s.map → _)
    rcases d.cases with ⟨e1, e2⟩ | ⟨r, new, -, c⟩
    · exact ⟨Nat.le_of_eq e2.symm, fun x => absurd (by simp only [State.map, e1]) x⟩
    · have : s.key < ((model room).step s call).1.key := by rw [c.key]; exact Nat.lt_succ_self _
      exact ⟨Nat.le_of_lt this, fun _ => this⟩
  refused_unchanged mem s call why h e := by
    have d := model_did (always h).good call
    rw [e] at d
    generalize hy : Reply.refused why = reply at d
    generalize ((model room).step s call).1 = s' at *
    cases d with
    | refused => rfl
    | _ => cases hy
  frame_rule mem s h := frame_rule_right (always h).good
  gives_what_it_has mem s kind first count h live hk hc hf free h1 h2 :=
    gives (always h).good live hk hc hf free h1 h2

end LeanBoot.Spec.MemoryMap

/-!
# Memory map: the core that runs keeps the promises

The core as a machine, for the promises of `LeanBoot.MemoryMap.Promise`.
-/

namespace LeanBoot.Core.MemoryMap

open LeanBoot.MemoryMap LeanBoot.Spec.MemoryMap
open Mem (word put)
open Rows

variable {w : UInt64} {m : Mem w} {s : State}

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
    simp only [Sizes.hold, Sizes.mem, Mem.read, Mem.words_holding, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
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

-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.MemoryMap.Start

/-!
# Memory map: the specification keeps the promises

`model` is the specification as a machine. `model_kept` proves every promise of
`LeanBoot.MemoryMap.Promise` for it, so they can all hold together.
-/

namespace LeanBoot.Spec.MemoryMap

open LeanBoot.MemoryMap

variable {room : Nat} {s s' : State}

/-! ## The machine -/

/-- A program can name this kind: a number of its own is a 64-bit one, and is not one that
UEFI gave a meaning. -/
def KindFits : Kind → Prop
  | .custom number => 0x70000000 ≤ number ∧ number < 2 ^ 64
  | _ => True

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

/-- The answer to a call that no program can make. -/
def State.misfit (s : State) : State × Reply :=
  (s, .refused (if s.ended then .ended else .invalidParameter))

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

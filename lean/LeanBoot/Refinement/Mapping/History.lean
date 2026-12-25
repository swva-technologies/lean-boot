-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Mapping.Steps

/-!
# Page mapping: what the specification keeps

`Past` ties the state to all calls so far and their answers. It is about pages and numbers, and
not about words or entries. The promises follow from it.
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping

variable {s : State} {room : Nat}

/-- A call in the words of the promises. -/
def said : Ask → Call
  | .ram a n => .ram ⟨a, n⟩
  | .hide a n => .hide ⟨a, n⟩
  | .place a n => .place ⟨a, n⟩
  | .device a n least align => .device ⟨a, n⟩ least align
  | .divide a n => .divide ⟨a, n * 4096⟩
  | .permit a n use => .permit ⟨a, n * 4096⟩ use

/-- The firmware's parts as bytes. -/
def firmware (l : Layout) : Firmware where
  whole := ⟨l.first * 4096, (l.last - l.first) * 4096⟩
  code := ⟨l.first * 4096, (l.constants - l.first) * 4096⟩
  constants := ⟨l.constants * 4096, (l.data - l.constants) * 4096⟩
  guard := ⟨l.guard * 4096, (l.stack - l.guard) * 4096⟩

theorem touches_iff {a n x : Nat} (h : n ≠ 0) : Touches ⟨a, n⟩ x ↔
    (touched a n).1 ≤ x / 4096 ∧ x / 4096 < (touched a n).2 := by
  unfold Touches Span.Holds touched
  constructor
  · rintro ⟨y, h1, h2⟩; dsimp only at *; omega
  · intro h1
    dsimp only at *
    by_cases c : a / 4096 = x / 4096
    · exact ⟨a, by omega, c⟩
    · exact ⟨x / 4096 * 4096, by omega, by omega⟩

theorem touches_none {a x : Nat} : ¬ Touches ⟨a, 0⟩ x := by
  rintro ⟨y, h1, -⟩; unfold Span.Holds at h1; dsimp only at h1; omega

theorem covers_iff {a n x : Nat} : Covers ⟨a, n⟩ x ↔
    (inside a n).1 ≤ x / 4096 ∧ x / 4096 < (inside a n).2 := by
  unfold Covers Span.Holds inside
  constructor
  · intro h
    have h1 := h (x / 4096 * 4096) (by omega)
    have h2 := h (x / 4096 * 4096 + 4095) (by omega)
    dsimp only at *; omega
  · intro h y e; dsimp only at *; omega

theorem touches_pages {a b x : Nat} : Touches ⟨a * 4096, (b - a) * 4096⟩ x ↔
    a ≤ x / 4096 ∧ x / 4096 < b := by
  by_cases h : a < b
  · rw [touches_iff (by omega)]; unfold touched; dsimp only; omega
  · rw [show b - a = 0 by omega, Nat.zero_mul]
    exact ⟨fun h => absurd h touches_none, by omega⟩

/-- What all calls so far and their answers leave. -/
structure Past (h : List (Ask × Answer)) (s : State) : Prop extends Safe s where
  /-- The state makes sense. -/
  good : Good s
  /-- Memory is in the pages of a range that was mapped. -/
  mapped : ∀ p, s.access p ≠ .nothing → s.access p ≠ .device →
    ∃ a n, (.ram a n, .done) ∈ h ∧ (inside a n).1 ≤ p ∧ p < (inside a n).2
  /-- Every range that was told is known, unless there were too many. -/
  told : ∀ a n x, (.ram a n, x) ∈ h → n ≠ 0 → a + n ≤ 2 ^ 64 →
    touched a n ∈ s.ram ∨ s.stage = .closed ∧ x ≠ .done
  /-- A call that is done has a range that does not wrap. -/
  short : ∀ a n, (.ram a n, .done) ∈ h → n ≠ 0 → a + n ≤ 2 ^ 64
  /-- Nothing is hidden before all RAM is told. -/
  before : s.stage = .telling → ∀ a n, (.hide a n, .done) ∈ h → n = 0
  /-- A device was given, and is apart from RAM and the firmware. -/
  device : ∀ p, s.access p = .device →
    (∃ a n least align, (.device a n least align, .done) ∈ h ∧ n ≠ 0 ∧
      (touched a n).1 ≤ p ∧ p < (touched a n).2) ∧
    (∀ a n, (.ram a n, .done) ∈ h → n ≠ 0 → ¬ ((touched a n).1 ≤ p ∧ p < (touched a n).2)) ∧
    ¬ (s.layout.first ≤ p ∧ p < s.layout.last)
  /-- What is hidden is not memory. -/
  hidden : ∀ a n, (.hide a n, .done) ∈ h → n ≠ 0 → ∀ p, (touched a n).1 ≤ p →
    p < (touched a n).2 → s.access p = .nothing ∨ s.access p = .device
  /-- The firmware keeps its rights. -/
  placed : s.stage = .ready ∨ (∃ a n, (.place a n, .done) ∈ h) →
    (s.stage = .ready ∨ s.stage = .closed) ∧ s.layout.good = true ∧
    ∀ p, s.layout.first ≤ p → p < s.layout.last → s.access p =
      if s.layout.guard ≤ p ∧ p < s.layout.stack then .nothing
      else if s.layout.constants ≤ p ∧ p < s.layout.data then .constants
      else if p < s.layout.constants then .code else .data
  /-- Only what a program was last given to put code in can be written and executed. -/
  opened : ∀ x, s.access (x / 4096) = .open →
    lastUse x (h.map fun y => (said y.1, y.2.reply)) = some .open
  /-- What was divided stays so. -/
  divided : ∀ a n, (.divide a n, .done) ∈ h →
    Cut (whole s.regions) (a / 4096) ∧ Cut (whole s.regions) (a / 4096 + n)

/-! ## Regions never go -/

theorem give_behind (r : Nat × Nat) (l : List (Nat × Nat)) :
    l <+: (Spec.Mapping.give room l r).1 := by
  unfold Spec.Mapping.give
  split
  · exact List.prefix_refl _
  · split
    · exact List.prefix_append _ _
    · exact List.prefix_refl _

theorem cut_behind (edge : Nat) (l : List (Nat × Nat)) :
    l <+: (Spec.Mapping.cut room l edge).1 := by
  unfold Spec.Mapping.cut
  dsimp only
  split
  · exact List.prefix_refl _
  · split
    · exact give_behind _ _
    · split
      · exact (give_behind _ _).trans (give_behind _ _)
      · exact give_behind _ _

theorem cuts_behind {edges : List Nat} : ∀ {l : List (Nat × Nat)}, l <+: (cuts room l edges).1 := by
  induction edges with
  | nil => exact List.prefix_refl _
  | cons e es ih =>
    intro l
    unfold cuts
    dsimp only
    split
    · exact (cut_behind _ _).trans ih
    · exact cut_behind _ _

theorem whole_mem {l l' : List (Nat × Nat)} (h : l <+: l') : ∀ r ∈ whole l, r ∈ whole l' := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h.subset hr)

/-- What a change of a range does. -/
theorem change_facts (s : State) (first last : Nat) (a : Access) :
    let x := s.change room first last a
    x.1.layout = s.layout ∧ x.1.ram = s.ram ∧ x.1.stage = s.stage ∧
      (∀ r ∈ whole s.regions, r ∈ whole x.1.regions) ∧
      (x.2 = .done ∧ (∀ p, x.1.access p = if first ≤ p ∧ p < last then a else s.access p) ∨
        x.2 = .full ∧ x.1.access = s.access) := by
  intro x
  unfold x State.change
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, fun _ h => h, .inl ⟨rfl, fun p => (ite_eq_right (by omega)).symm⟩⟩
  · split
    · exact ⟨rfl, rfl, rfl, whole_mem cuts_behind, .inl ⟨rfl, fun p => rfl⟩⟩
    · exact ⟨rfl, rfl, rfl, whole_mem cuts_behind, .inr ⟨rfl, rfl⟩⟩

/-! ## One more call -/

variable {h : List (Ask × Answer)} {s1 : State} {ask : Ask} {x : Answer}

theorem reply_done : x.reply = .done ↔ x = .done := by cases x <;> decide

theorem lastUse_other {a : Nat} {l : List (Call × Reply)} {c : Call} {r : Reply}
    (o : ∀ range use, c = .permit range use → r ≠ .done) :
    lastUse a ((c, r) :: l) = lastUse a l := by
  cases c <;> cases r <;> first | rfl | exact absurd rfl (o _ _ rfl)

/-- The stages only go forward. -/
structure Onward (a b : Stage) : Prop where
  /-- Not back from the end of the setup. -/
  late : a = .ready ∨ a = .closed → b = .ready ∨ b = .closed
  /-- Not to the end of the setup without placing the firmware. -/
  ready : b = .ready → a = .ready
  /-- Closed is closed. -/
  closed : a = .closed → b = .closed
  /-- Not back from hiding. -/
  telling : b = .telling → a = .telling

theorem Onward.refl (a : Stage) : Onward a a := ⟨id, id, id, id⟩

theorem Onward.early {a b : Stage} (o : Onward a b) (h : b = .telling ∨ b = .hiding) :
    a = .telling ∨ a = .hiding := by
  have := o.late
  rcases h with rfl | rfl <;> cases a <;> simp at *

/-- A call that changes the use of no page. -/
theorem Past.dull (p : Past h s) (g : Good s1) (stage : Onward s.stage s1.stage)
    (layout : s1.layout = s.layout) (access : s1.access = s.access)
    (ram : ∀ r ∈ s.ram, r ∈ s1.ram) (regions : ∀ r ∈ whole s.regions, r ∈ whole s1.regions)
    (new : ∀ a n, ask = .ram a n → n ≠ 0 → a + n ≤ 2 ^ 64 →
      touched a n ∈ s1.ram ∨ s1.stage = .closed ∧ x ≠ .done)
    (done : x = .done → (∃ a, ask = .ram a 0) ∨ (∃ a, ask = .hide a 0) ∨
      ∃ a n, ask = .divide a n ∧ Cut (whole s1.regions) (a / 4096) ∧
        Cut (whole s1.regions) (a / 4096 + n)) : Past ((ask, x) :: h) s1 where
  quiet e q := by rw [access]; exact p.quiet (stage.early e) q
  known q h1 h2 := by
    rw [access] at h1 h2
    obtain ⟨r, hr, z⟩ := p.known q h1 h2
    exact ⟨r, ram r hr, z⟩
  good := g
  mapped q h1 h2 := by
    rw [access] at h1 h2
    obtain ⟨a, n, hm, z⟩ := p.mapped q h1 h2
    exact ⟨a, n, List.mem_cons_of_mem _ hm, z⟩
  told a n y hm n0 l := by
    rcases List.mem_cons.mp hm with e | hm
    · obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      exact new a n e1.symm n0 l
    · exact (p.told a n y hm n0 l).imp (ram _) (.imp_left stage.closed)
  short a n hm n0 := by
    rcases List.mem_cons.mp hm with e | hm
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rcases done e2.symm with ⟨b, e⟩ | ⟨b, e⟩ | ⟨b, k, e, -⟩ <;> rw [e] at e1 <;> cases e1
      exact absurd rfl n0
    · exact p.short a n hm n0
  before t a n hm := by
    rcases List.mem_cons.mp hm with e | hm
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rcases done e2.symm with ⟨b, e⟩ | ⟨b, e⟩ | ⟨b, k, e, -⟩ <;> rw [e] at e1 <;> cases e1
      rfl
    · exact p.before (stage.telling t) a n hm
  device q hq := by
    rw [access] at hq
    obtain ⟨⟨a, n, l, al, hm, z⟩, b, c⟩ := p.device q hq
    refine ⟨⟨a, n, l, al, List.mem_cons_of_mem _ hm, z⟩, fun a n hm n0 => ?_, by rw [layout]; exact c⟩
    rcases List.mem_cons.mp hm with e | hm
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rcases done e2.symm with ⟨b, e⟩ | ⟨b, e⟩ | ⟨b, k, e, -⟩ <;> rw [e] at e1 <;> cases e1
      exact absurd rfl n0
    · exact b a n hm n0
  hidden a n hm n0 := by
    rw [access]
    rcases List.mem_cons.mp hm with e | hm
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rcases done e2.symm with ⟨b, e⟩ | ⟨b, e⟩ | ⟨b, k, e, -⟩ <;> rw [e] at e1 <;> cases e1
      exact absurd rfl n0
    · exact p.hidden a n hm n0
  placed q := by
    rw [access, layout]
    have := p.placed (q.imp stage.ready fun ⟨a, n, hm⟩ => by
      rcases List.mem_cons.mp hm with e | hm
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rcases done e2.symm with ⟨b, e⟩ | ⟨b, e⟩ | ⟨b, k, e, -⟩ <;> rw [e] at e1 <;> cases e1
      · exact ⟨a, n, hm⟩)
    exact ⟨stage.late this.1, this.2⟩
  opened a ha := by
    rw [access] at ha
    rw [List.map_cons, lastUse_other]
    · exact p.opened a ha
    · intro range use e d
      rcases done (reply_done.mp d) with ⟨b, e'⟩ | ⟨b, e'⟩ | ⟨b, k, e', -⟩ <;> rw [e'] at e <;> cases e
  divided a n hm := by
    rcases List.mem_cons.mp hm with e | hm
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rcases done e2.symm with ⟨b, e⟩ | ⟨b, e⟩ | ⟨b, k, e, z⟩ <;> rw [e] at e1 <;> cases e1
      exact z
    · exact (p.divided a n hm).imp (.mono · regions) (.mono · regions)

/-- A refusal. -/
theorem Past.refused (p : Past h s) (n : x ≠ .done) (ram : ∀ a n, ask ≠ .ram a n) :
    Past ((ask, x) :: h) s :=
  p.dull p.good (.refl _) rfl rfl (fun _ h => h) (fun _ h => h) (fun a n e => absurd e (ram a n))
    fun h => absurd h n

/-- What the fields about older calls need of a call that is done. -/
theorem old_mem {y : Ask × Answer} (hm : y ∈ (ask, x) :: h) (n : y.1 ≠ ask) : y ∈ h :=
  (List.mem_cons.mp hm).resolve_left fun e => n (by rw [e])

theorem Past.ram (p : Past h s) {a n : Nat} (g : Good s1) (t : s.stage = .telling)
    (short : a + n ≤ 2 ^ 64) (stage : s1.stage = s.stage)
    (ram : s1.ram = s.ram ++ [touched a n])
    (regions : ∀ r ∈ whole s.regions, r ∈ whole s1.regions)
    (access : ∀ q, s1.access q = if (inside a n).1 ≤ q ∧ q < (inside a n).2 then .data
      else s.access q) : Past ((.ram a n, .done) :: h) s1 := by
  have nd := p.quiet (.inl t)
  have nd1 : ∀ q, s1.access q ≠ .device := fun q => by
    rw [access]; split
    · nofun
    · exact nd q
  have grow : ∀ r ∈ s.ram, r ∈ s1.ram := fun r h => by rw [ram]; exact List.mem_append_left _ h
  have np : ¬ ∃ a n, (.place a n, .done) ∈ h := fun e => by
    have := (p.placed (.inr e)).1; rw [t] at this; simp at this
  exact {
    quiet := fun _ => nd1
    known := fun q h1 h2 => by
      by_cases c : (inside a n).1 ≤ q ∧ q < (inside a n).2
      · refine ⟨touched a n, by rw [ram]; simp, ?_⟩
        unfold inside at c; unfold touched; dsimp only at *; omega
      · rw [access, ite_eq_right c] at h1
        obtain ⟨r, hr, z⟩ := p.known q h1 (nd q)
        exact ⟨r, grow r hr, z⟩
    good := g
    mapped := fun q h1 h2 => by
      by_cases c : (inside a n).1 ≤ q ∧ q < (inside a n).2
      · exact ⟨a, n, List.mem_cons_self, c⟩
      · rw [access, ite_eq_right c] at h1
        obtain ⟨b, k, hm, z⟩ := p.mapped q h1 (nd q)
        exact ⟨b, k, List.mem_cons_of_mem _ hm, z⟩
    told := fun b k y hm k0 l => by
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact .inl (by rw [ram]; simp)
      · exact (p.told b k y hm k0 l).imp (grow _) (.imp_left fun h => by rw [stage]; exact h)
    short := fun b k hm k0 => by
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact short
      · exact p.short b k hm k0
    before := fun _ b k hm => p.before t b k (old_mem hm nofun)
    device := fun q hq => absurd hq (nd1 q)
    hidden := fun b k hm k0 => absurd (p.before t b k (old_mem hm nofun)) k0
    placed := fun q => by
      rw [stage, t] at q
      exact absurd (q.resolve_left nofun |>.imp fun a ⟨n, hm⟩ => ⟨n, old_mem hm nofun⟩) np
    opened := fun b hb => by
      rw [access] at hb
      split at hb
      · cases hb
      · exact p.opened b hb
    divided := fun b k hm => (p.divided b k (old_mem hm nofun)).imp (.mono · regions)
      (.mono · regions) }

theorem Past.hide (p : Past h s) {a n : Nat} (g : Good s1)
    (t : s.stage = .telling ∨ s.stage = .hiding) (stage : s1.stage = .hiding)
    (ram : s1.ram = s.ram) (regions : ∀ r ∈ whole s.regions, r ∈ whole s1.regions)
    (access : ∀ q, s1.access q = if (touched a n).1 ≤ q ∧ q < min (touched a n).2 limit
      then .nothing else s.access q) : Past ((.hide a n, .done) :: h) s1 := by
  have nd := p.quiet t
  have old : ∀ q, s1.access q = .nothing ∨ s1.access q = s.access q := fun q => by
    rw [access]; split
    · exact .inl rfl
    · exact .inr rfl
  have nd1 : ∀ q, s1.access q ≠ .device := fun q e => by
    rcases old q with o | o <;> rw [o] at e
    · cases e
    · exact nd q e
  have np : ¬ ∃ a n, (.place a n, .done) ∈ h := fun e => by
    have := (p.placed (.inr e)).1; rcases t with t | t <;> rw [t] at this <;> simp at this
  exact {
    quiet := fun _ => nd1
    known := fun q h1 _ => by
      rw [(old q).resolve_left h1] at h1; rw [ram]; exact p.known q h1 (nd q)
    good := g
    mapped := fun q h1 _ => by
      rw [(old q).resolve_left h1] at h1
      obtain ⟨b, k, hm, z⟩ := p.mapped q h1 (nd q)
      exact ⟨b, k, List.mem_cons_of_mem _ hm, z⟩
    told := fun b k y hm k0 l => by
      have := p.told b k y (old_mem hm nofun) k0 l
      rw [ram]
      exact this.imp_right fun ⟨c, _⟩ => by rcases t with t | t <;> rw [t] at c <;> cases c
    short := fun b k hm => p.short b k (old_mem hm nofun)
    before := fun e => by rw [stage] at e; cases e
    device := fun q hq => absurd hq (nd1 q)
    hidden := fun b k hm k0 q h1 h2 => by
      rcases List.mem_cons.mp hm with e | hm
      · cases e
        by_cases c : q < limit
        · rw [access, ite_eq_left (by omega)]; exact .inl rfl
        · exact .inl (g.high q (by unfold limit at c; omega))
      · rcases old q with o | o
        · exact .inl o
        · rw [o]; exact p.hidden b k hm k0 q h1 h2
    placed := fun q => by
      rw [stage] at q
      exact absurd (q.resolve_left nofun |>.imp fun a ⟨n, hm⟩ => ⟨n, old_mem hm nofun⟩) np
    opened := fun b hb => by
      rcases old (b / 4096) with o | o <;> rw [o] at hb
      · cases hb
      · exact p.opened b hb
    divided := fun b k hm => (p.divided b k (old_mem hm nofun)).imp (.mono · regions)
      (.mono · regions) }

theorem Past.place (p : Past h s) {a n : Nat} (g : Good s1)
    (t : s.stage = .telling ∨ s.stage = .hiding) (stage : s1.stage = .ready)
    (layout : s1.layout = s.layout) (ram : s1.ram = s.ram)
    (regions : ∀ r ∈ whole s.regions, r ∈ whole s1.regions)
    (mem : ∀ q, s.layout.first ≤ q → q < s.layout.last → s.access q = .data)
    (access : ∀ q, s1.access q = if s.layout.guard ≤ q ∧ q < s.layout.stack then .nothing
      else if s.layout.constants ≤ q ∧ q < s.layout.data then .constants
      else if s.layout.first ≤ q ∧ q < s.layout.constants then .code else s.access q) :
    Past ((.place a n, .done) :: h) s1 := by
  have nd := p.quiet t
  have good := g.layout (by rw [stage]; nofun)
  rw [layout] at good
  have good' := good
  unfold Layout.good at good'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at good'
  have out : ∀ q, ¬ (s.layout.first ≤ q ∧ q < s.layout.last) → s1.access q = s.access q :=
    fun q c => by
      rw [access, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have was : ∀ q, s1.access q ≠ .nothing → s.access q ≠ .nothing := fun q h1 => by
    by_cases c : s.layout.first ≤ q ∧ q < s.layout.last
    · rw [mem q c.1 c.2]; nofun
    · rw [← out q c]; exact h1
  have same : ∀ q v, v ≠ .nothing → v ≠ .constants → v ≠ .code → s1.access q = v →
      s.access q = v := fun q v h1 h2 h3 e => by
    rw [access] at e
    split at e
    · exact absurd e.symm h1
    · split at e
      · exact absurd e.symm h2
      · split at e
        · exact absurd e.symm h3
        · exact e
  exact {
    quiet := fun e => by rw [stage] at e; simp at e
    known := fun q h1 _ => by rw [ram]; exact p.known q (was q h1) (nd q)
    good := g
    mapped := fun q h1 _ => by
      obtain ⟨b, k, hm, z⟩ := p.mapped q (was q h1) (nd q)
      exact ⟨b, k, List.mem_cons_of_mem _ hm, z⟩
    told := fun b k y hm k0 l => by
      have := p.told b k y (old_mem hm nofun) k0 l
      rw [ram]
      exact this.imp_right fun ⟨c, _⟩ => by rcases t with t | t <;> rw [t] at c <;> cases c
    short := fun b k hm => p.short b k (old_mem hm nofun)
    before := fun e => by rw [stage] at e; cases e
    device := fun q hq => absurd (same q .device nofun nofun nofun hq) (nd q)
    hidden := fun b k hm k0 q h1 h2 => by
      have := p.hidden b k (old_mem hm nofun) k0 q h1 h2
      rw [out q fun c => by rw [mem q c.1 c.2] at this; simp at this]
      exact this
    placed := fun _ => by
      refine ⟨.inl stage, by rw [layout]; exact good, fun q h1 h2 => ?_⟩
      rw [layout] at h1 h2 ⊢
      rw [access]
      split
      · rfl
      · split
        · rfl
        · by_cases c : q < s.layout.constants
          · rw [ite_eq_left ⟨h1, c⟩, ite_eq_left c]
          · rw [ite_eq_right (fun h => c h.2), ite_eq_right c]; exact mem q h1 h2
    opened := fun b hb => p.opened b (same _ _ nofun nofun nofun hb)
    divided := fun b k hm => (p.divided b k (old_mem hm nofun)).imp (.mono · regions)
      (.mono · regions) }

theorem Past.map_device (p : Past h s) {a n least align : Nat} (g : Good s1)
    (t : s.stage = .ready) (stage : s1.stage = s.stage) (layout : s1.layout = s.layout)
    (ram : s1.ram = s.ram) (regions : ∀ r ∈ whole s.regions, r ∈ whole s1.regions)
    (fit : s.fit a n least align = .done)
    (access : ∀ q, s1.access q = if (touched a n).1 ≤ q ∧ q < (touched a n).2 then .device
      else s.access q) : Past ((.device a n least align, .done) :: h) s1 := by
  unfold State.fit at fit
  split at fit
  · cases fit
  next n1 =>
  split at fit
  · cases fit
  split at fit
  · cases fit
  next n3 =>
  rw [Bool.or_eq_true, List.any_eq_true, not_or] at n3
  obtain ⟨f, r⟩ := n3
  unfold meet at f r
  simp only [Bool.and_eq_true, decide_eq_true_eq] at f r
  have old : ∀ q, s1.access q ≠ .device → s1.access q = s.access q := fun q h => by
    rw [access] at h ⊢
    split
    next c => rw [ite_eq_left c] at h; exact absurd rfl h
    · rfl
  exact {
    quiet := fun e => by rw [stage, t] at e; simp at e
    known := fun q h1 h2 => by
      rw [old q h2] at h1 h2; rw [ram]; exact p.known q h1 h2
    good := g
    mapped := fun q h1 h2 => by
      rw [old q h2] at h1 h2
      obtain ⟨b, k, hm, z⟩ := p.mapped q h1 h2
      exact ⟨b, k, List.mem_cons_of_mem _ hm, z⟩
    told := fun b k y hm k0 l => by
      rw [ram, stage]; exact p.told b k y (old_mem hm nofun) k0 l
    short := fun b k hm => p.short b k (old_mem hm nofun)
    before := fun e => by rw [stage, t] at e; cases e
    device := fun q hq => by
      by_cases c : (touched a n).1 ≤ q ∧ q < (touched a n).2
      · refine ⟨⟨a, n, least, align, List.mem_cons_self, fun h => n1 (.inl h), c⟩,
          fun b k hm k0 z => ?_, fun z => ?_⟩
        · have hm := old_mem hm nofun
          have := (p.told b k _ hm k0 (p.short b k hm k0)).resolve_right fun h => h.2 rfl
          exact r ⟨_, this, by omega⟩
        · rw [layout] at z; exact f (by omega)
      · rw [access, ite_eq_right c] at hq
        obtain ⟨⟨a, n, l, al, hm, z⟩, b, c⟩ := p.device q hq
        exact ⟨⟨a, n, l, al, List.mem_cons_of_mem _ hm, z⟩,
          fun a n hm => b a n (old_mem hm nofun), by rw [layout]; exact c⟩
    hidden := fun b k hm k0 q h1 h2 => by
      by_cases c : s1.access q = .device
      · exact .inr c
      · rw [old q c]; exact p.hidden b k (old_mem hm nofun) k0 q h1 h2
    placed := fun _ => by
      obtain ⟨h1, h2, h3⟩ := p.placed (.inl t)
      rw [layout, stage]
      refine ⟨h1, h2, fun q l1 l2 => ?_⟩
      rw [access, ite_eq_right (by omega)]; exact h3 q l1 l2
    opened := fun b hb => by
      rw [old _ (by rw [hb]; nofun)] at hb; exact p.opened b hb
    divided := fun b k hm => (p.divided b k (old_mem hm nofun)).imp (.mono · regions)
      (.mono · regions) }

theorem readable {a : Access} (h : a.meets .read = true) : a ≠ .nothing ∧ a ≠ .device := by
  revert h; cases a <;> decide

theorem Past.permit (p : Past h s) {a n : Nat} {use : Use} (g : Good s1)
    (t : s.stage = .ready) (stage : s1.stage = s.stage) (layout : s1.layout = s.layout)
    (ram : s1.ram = s.ram) (regions : ∀ r ∈ whole s.regions, r ∈ whole s1.regions)
    (al : a % 4096 = 0)
    (apart : ∀ q, a / 4096 ≤ q → q < a / 4096 + n → ¬ (s.layout.first ≤ q ∧ q < s.layout.last))
    (mem : ∀ q, a / 4096 ≤ q → q < a / 4096 + n → s.access q ≠ .nothing ∧ s.access q ≠ .device)
    (access : ∀ q, s1.access q = if a / 4096 ≤ q ∧ q < a / 4096 + n then access use
      else s.access q) : Past ((.permit a n use, .done) :: h) s1 := by
  have was : ∀ q, s1.access q ≠ .nothing → s1.access q ≠ .device →
      s.access q ≠ .nothing ∧ s.access q ≠ .device := fun q h1 h2 => by
    by_cases c : a / 4096 ≤ q ∧ q < a / 4096 + n
    · exact mem q c.1 c.2
    · rw [access, ite_eq_right c] at h1 h2; exact ⟨h1, h2⟩
  exact {
    quiet := fun e => by rw [stage, t] at e; simp at e
    known := fun q h1 h2 => by
      obtain ⟨h1, h2⟩ := was q h1 h2; rw [ram]; exact p.known q h1 h2
    good := g
    mapped := fun q h1 h2 => by
      obtain ⟨h1, h2⟩ := was q h1 h2
      obtain ⟨b, k, hm, z⟩ := p.mapped q h1 h2
      exact ⟨b, k, List.mem_cons_of_mem _ hm, z⟩
    told := fun b k y hm k0 l => by
      rw [ram, stage]; exact p.told b k y (old_mem hm nofun) k0 l
    short := fun b k hm => p.short b k (old_mem hm nofun)
    before := fun e => by rw [stage, t] at e; cases e
    device := fun q hq => by
      rw [access] at hq
      split at hq
      · cases use <;> cases hq
      · obtain ⟨⟨a, n, l, al, hm, z⟩, b, c⟩ := p.device q hq
        exact ⟨⟨a, n, l, al, List.mem_cons_of_mem _ hm, z⟩,
          fun a n hm => b a n (old_mem hm nofun), by rw [layout]; exact c⟩
    hidden := fun b k hm k0 q h1 h2 => by
      have := p.hidden b k (old_mem hm nofun) k0 q h1 h2
      rw [access, ite_eq_right fun c => ?_]
      · exact this
      · exact this.elim (mem q c.1 c.2).1 (mem q c.1 c.2).2
    placed := fun _ => by
      obtain ⟨h1, h2, h3⟩ := p.placed (.inl t)
      rw [layout, stage]
      refine ⟨h1, h2, fun q l1 l2 => ?_⟩
      rw [access, ite_eq_right fun c => apart q c.1 c.2 ⟨l1, l2⟩]; exact h3 q l1 l2
    opened := fun b hb => by
      show (if a ≤ b ∧ b < a + n * 4096 then some use else lastUse b _) = _
      rw [access] at hb
      by_cases c : a / 4096 ≤ b / 4096 ∧ b / 4096 < a / 4096 + n
      · rw [ite_eq_left c] at hb
        rw [ite_eq_left (by omega)]
        cases use <;> cases hb; rfl
      · rw [ite_eq_right c] at hb
        rw [ite_eq_right (by omega)]; exact p.opened b hb
    divided := fun b k hm => (p.divided b k (old_mem hm nofun)).imp (.mono · regions)
      (.mono · regions) }

/-- Every call keeps what is known. -/
theorem past_step (p : Past h s) (ask : Ask) (g : Good (step room s ask).1) :
    Past ((ask, (step room s ask).2) :: h) (step room s ask).1 := by
  cases ask with
  | ram a n =>
    unfold step at g ⊢
    dsimp only at g ⊢
    split at g
    next n0 =>
      rw [ite_eq_left n0]; subst n0
      exact p.dull g (.refl _) rfl rfl (fun _ h => h) (fun _ h => h)
        (fun a n e n0 => by cases e; exact absurd rfl n0) fun _ => .inl ⟨a, rfl⟩
    next n0 =>
    rw [ite_eq_right n0]
    split at g
    next o =>
      rw [ite_eq_left o]
      exact p.dull g (.refl _) rfl rfl (fun _ h => h) (fun _ h => h)
        (fun a n e _ l => by cases e; omega) nofun
    next o =>
    rw [ite_eq_right o]
    split at g
    next f =>
      rw [ite_eq_left f]
      exact p.dull g ⟨fun _ => .inr rfl, nofun, fun _ => rfl, nofun⟩ rfl rfl (fun _ h => h)
        (fun _ h => h) (fun a n e _ l => .inr ⟨rfl, nofun⟩) nofun
    next f =>
    rw [ite_eq_right f]
    have new : ∀ b k, Ask.ram a n = .ram b k → k ≠ 0 → b + k ≤ 2 ^ 64 →
        touched b k ∈ s.ram ++ [touched a n] := fun b k e _ _ => by cases e; simp
    split at g
    next t =>
      rw [ite_eq_left t]
      exact p.dull g (.refl _) rfl rfl (fun _ h => List.mem_append_left _ h) (fun _ h => h)
        (fun b k e k0 l => .inl (new b k e k0 l)) nofun
    next t =>
    rw [ite_eq_right t]
    split at g
    next y =>
      rw [ite_eq_left y]
      exact p.dull g (.refl _) rfl rfl (fun _ h => List.mem_append_left _ h) (fun _ h => h)
        (fun b k e k0 l => .inl (new b k e k0 l)) nofun
    next y =>
    rw [ite_eq_right y]
    obtain ⟨c1, c2, c3, c4, c5⟩ := change_facts (room := room)
      { s with ram := s.ram ++ [touched a n] } (inside a n).1 (inside a n).2 .data
    rcases c5 with ⟨c5, c6⟩ | ⟨c5, c6⟩
    · rw [c5]
      exact p.ram g (Classical.not_not.mp t) (by omega) c3 c2 c4 c6
    · rw [c5]
      exact p.dull g (by rw [c3]; exact .refl _) c1 c6
        (fun _ h => by rw [c2]; exact List.mem_append_left _ h) c4
        (fun b k e k0 l => .inl (by rw [c2]; exact new b k e k0 l)) nofun
  | hide a n =>
    unfold step at g ⊢
    dsimp only at g ⊢
    split at g
    next n0 =>
      rw [ite_eq_left n0]; subst n0
      exact p.dull g (.refl _) rfl rfl (fun _ h => h) (fun _ h => h) nofun
        fun _ => .inr (.inl ⟨a, rfl⟩)
    next n0 =>
    rw [ite_eq_right n0]
    split at g
    next o => rw [ite_eq_left o]; exact p.refused nofun nofun
    next o =>
    rw [ite_eq_right o]
    split at g
    next t => rw [ite_eq_left t]; exact p.refused nofun nofun
    next t =>
    rw [ite_eq_right t]
    have t : s.stage = .telling ∨ s.stage = .hiding := by
      cases e : s.stage <;> simp [e] at t ⊢
    obtain ⟨c1, c2, c3, c4, c5⟩ := change_facts (room := room)
      { s with stage := .hiding } (touched a n).1 (min (touched a n).2 limit) .nothing
    rcases c5 with ⟨c5, c6⟩ | ⟨c5, c6⟩
    · rw [c5]
      exact p.hide g t c3 c2 c4 c6
    · rw [c5]
      refine p.dull g ?_ c1 c6 (fun _ h => by rw [c2]; exact h) c4 nofun nofun
      rw [c3]
      rcases t with t | t <;> rw [t] <;>
        exact ⟨by simp, nofun, nofun, nofun⟩
  | place a n =>
    unfold step State.place at g ⊢
    dsimp only at g ⊢
    split at g
    next t => rw [ite_eq_left t]; exact p.refused nofun nofun
    next t =>
    rw [ite_eq_right t]
    have t : s.stage = .telling ∨ s.stage = .hiding := by
      cases e : s.stage <;> simp [e] at t ⊢
    split at g
    next t => rw [ite_eq_left t]; exact p.refused nofun nofun
    next mem =>
    rw [ite_eq_right mem]
    split at g
    next t => rw [ite_eq_left t]; exact p.refused nofun nofun
    next y =>
    rw [ite_eq_right y]
    split at g
    next t => rw [ite_eq_left t]; exact p.refused nofun nofun
    next y =>
    rw [ite_eq_right y]
    rw [Bool.not_eq_true, Bool.not_eq_false'] at mem
    split at g
    next c =>
      rw [ite_eq_left c]
      refine p.place g t rfl rfl rfl (whole_mem cuts_behind)
        (fun q h1 h2 => of_decide_eq_true (every_iff.mp mem q h1 h2)) fun q => rfl
    next c =>
      rw [ite_eq_right c]
      exact p.dull g (.refl _) rfl rfl (fun _ h => h) (whole_mem cuts_behind) nofun nofun
  | device a n least align =>
    unfold step at g ⊢
    dsimp only at g ⊢
    split at g
    next t => rw [ite_eq_left t]; exact p.refused nofun nofun
    next t =>
    rw [ite_eq_right t]
    split at g
    next f => rw [ite_eq_left f]; exact p.refused f nofun
    next f =>
    rw [ite_eq_right f]
    split at g
    next t => rw [ite_eq_left t]; exact p.refused nofun nofun
    next y =>
    rw [ite_eq_right y]
    obtain ⟨c1, c2, c3, c4, c5⟩ := change_facts (room := room) s (touched a n).1 (touched a n).2
      .device
    rcases c5 with ⟨c5, c6⟩ | ⟨c5, c6⟩
    · rw [c5]
      exact p.map_device g (Classical.not_not.mp t) c3 c1 c2 c4 (Classical.not_not.mp f) c6
    · rw [c5]
      exact p.dull g (by rw [c3]; exact .refl _) c1 c6 (fun _ h => by rw [c2]; exact h) c4
        nofun nofun
  | divide a n =>
    unfold step at g ⊢
    dsimp only at g ⊢
    split at g
    next t => rw [ite_eq_left t]; exact p.refused nofun nofun
    next t =>
    rw [ite_eq_right t]
    split at g
    next t => rw [ite_eq_left t]; exact p.refused nofun nofun
    next f =>
    rw [ite_eq_right f]
    refine p.dull g (.refl _) rfl rfl (fun _ h => h) (whole_mem cuts_behind) nofun fun e => ?_
    have y : (cuts room s.regions [a / 4096, a / 4096 + n]).2 = true :=
      Classical.byContradiction fun y => by rw [ite_eq_right y] at e; cases e
    rw [Bool.not_eq_true, Bool.not_eq_false'] at f
    unfold State.programs at f
    simp only [Bool.and_eq_true, decide_eq_true_eq] at f
    have li := f.1.1.2
    unfold limit at li
    have c := (cuts_gave (room := room) (edges := [a / 4096, a / 4096 + n]) p.good.shaped p.good.even
      (by simp; omega)).2 y
    exact .inr (.inr ⟨a, n, rfl, c _ (by simp), c _ (by simp)⟩)
  | permit a n use =>
    unfold step at g ⊢
    dsimp only at g ⊢
    split at g
    next t => rw [ite_eq_left t]; exact p.refused nofun nofun
    next t =>
    rw [ite_eq_right t]
    split at g
    next t => rw [ite_eq_left t]; exact p.refused nofun nofun
    next f =>
    rw [ite_eq_right f]
    rw [Bool.not_eq_true, Bool.not_eq_false'] at f
    unfold State.programs at f
    simp only [Bool.and_eq_true, decide_eq_true_eq] at f
    obtain ⟨⟨⟨⟨f1, -⟩, -⟩, f4⟩, f5⟩ := f
    rw [Bool.not_eq_true'] at f4
    unfold meet at f4
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at f4
    obtain ⟨c1, c2, c3, c4, c5⟩ := change_facts (room := room) s (a / 4096) (a / 4096 + n)
      (access use)
    rcases c5 with ⟨c5, c6⟩ | ⟨c5, c6⟩
    · rw [c5]
      exact p.permit g (Classical.not_not.mp t) c3 c1 c2 c4 f1 (fun q _ _ _ => by omega)
        (fun q h1 h2 => readable (every_iff.mp f5 q h1 h2)) c6
    · rw [c5]
      exact p.dull g (by rw [c3]; exact .refl _) c1 c6 (fun _ h => by rw [c2]; exact h) c4
        nofun nofun

/-- Before any call. -/
theorem past_fresh (base : Nat) (l : Layout) : Past [] (fresh base l) where
  quiet _ _ := nofun
  known _ h := absurd rfl h
  good := {
    shaped := shaped_whole
    even := fun _ _ _ _ _ _ _ _ => rfl
    high := fun _ _ => rfl
    layout := fun h => by
      unfold fresh at h ⊢
      dsimp only at h ⊢
      split at h
      next c => simp only [Bool.and_eq_true] at c; exact c.1.1
      · exact absurd rfl h }
  mapped _ h := absurd rfl h
  told _ _ _ h := nomatch h
  short _ _ h := nomatch h
  before _ _ _ h := nomatch h
  device _ h := nomatch h
  hidden _ _ h := nomatch h
  placed h := by
    rcases h with h | ⟨_, _, h⟩
    · unfold fresh at h; dsimp only at h; split at h <;> cases h
    · cases h
  opened _ h := nomatch h
  divided _ _ h := nomatch h

end LeanBoot.Core.Mapping

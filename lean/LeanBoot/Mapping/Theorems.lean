-- SPDX-License-Identifier: MIT
import LeanBoot.Mapping.Refinement.Linked

/-!
# Page mapping: which regions have tables
-/

namespace LeanBoot.Spec.Mapping

open LeanBoot.Mapping

variable {l l' : List (Nat × Nat)} {r : Nat × Nat} {access : Nat → Access}

/-! ## Giving tables -/

variable {room : Nat} {regions : List (Nat × Nat)}

/-- Edges that are cut already need no table. -/
theorem cut_again {edge : Nat} (c : Cut (whole regions) edge) :
    cut room regions edge = (regions, true) := by
  have a : edge % 2 ^ 18 ≠ 0 → (edge / 2 ^ 18 * 2 ^ 18, 512) ∈ regions := fun n =>
    (mem_whole (show 512 ≠ 2 ^ 18 by decide)).mp (c.1 n)
  have b : edge % 512 ≠ 0 → (edge / 512 * 512, 1) ∈ regions := fun n =>
    (mem_whole (show 1 ≠ 2 ^ 18 by decide)).mp (c.2 n)
  unfold cut
  dsimp only
  split
  next => rfl
  next n =>
    have x : give room regions (edge / 2 ^ 18 * 2 ^ 18, 512) = (regions, true) := ite_eq_left (a n)
    rw [x]
    split
    next => rfl
    next n' => exact ite_eq_left (b n')

end LeanBoot.Spec.Mapping

/-!
# Page mapping: what the specification keeps
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping

variable {s : State} {room : Nat}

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

variable {h : List (Ask × Answer)} {s1 : State} {ask : Ask} {x : Answer}

end LeanBoot.Core.Mapping

/-!
# Page mapping: what one call of the specification does
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping

variable {s : State} {room : Nat}

/-- What a call that is done has done. -/
def Right (s s1 : State) : Ask → Prop
  | .ram a n => ∀ p, (inside a n).1 ≤ p → p < (inside a n).2 → s1.access p = .data
  | .hide _ _ => True
  | .place a n => n ≠ 0 ∧ ∀ p, (touched a n).1 ≤ p → p < (touched a n).2 →
      s1.access p = .data ∧ ¬ (s.layout.first ≤ p ∧ p < s.layout.last)
  | .device a n least align => n ≠ 0 ∧ least ≤ n ∧ a % align = 0 ∧
      ∀ p, (touched a n).1 ≤ p → p < (touched a n).2 → s1.access p = .device
  | .divide _ _ => True
  | .permit a n use => a % 4096 = 0 ∧ ∀ p, a / 4096 ≤ p → p < a / 4096 + n → s1.access p = access use

/-- The pages that a call is about. -/
def About (s : State) (p : Nat) : Ask → Prop
  | .ram a n | .hide a n | .device a n _ _ => n ≠ 0 ∧ (touched a n).1 ≤ p ∧ p < (touched a n).2
  | .place _ _ => s.layout.first ≤ p ∧ p < s.layout.last
  | .divide _ _ => False
  | .permit a n _ => a % 4096 = 0 ∧ a / 4096 ≤ p ∧ p < a / 4096 + n

/-- What a call does to the use of pages. -/
structure Does (s : State) (ask : Ask) (x : State × Answer) : Prop where
  /-- The firmware stays where it is. -/
  layout : x.1.layout = s.layout
  /-- A refusal changes nothing. -/
  refused : x.2 ≠ .done → x.1.access = s.access
  /-- Other pages are as they were. -/
  others : ∀ p, ¬ About s p ask → x.1.access p = s.access p
  /-- It did what it says. -/
  right : x.2 = .done → Right s x.1 ask

theorem Does.same {ask : Ask} {x : State × Answer} (l : x.1.layout = s.layout)
    (h : x.1.access = s.access) (n : x.2 = .done → Right s x.1 ask) : Does s ask x :=
  ⟨l, fun _ => h, fun p _ => congrFun h p, n⟩

theorem Does.change {ask : Ask} {s0 : State} {first last : Nat} {a : Access}
    (e : s0.access = s.access) (l : s0.layout = s.layout)
    (about : ∀ p, first ≤ p → p < last → About s p ask)
    (right : ∀ s1 : State, (∀ p, s1.access p = if first ≤ p ∧ p < last then a else s.access p) →
      Right s s1 ask) : Does s ask (s0.change room first last a) := by
  obtain ⟨c1, -, -, -, c5⟩ := change_facts (room := room) s0 first last a
  rcases c5 with ⟨c5, c6⟩ | ⟨c5, c6⟩
  · rw [e] at c6
    exact ⟨c1.trans l, fun h => absurd c5 h, fun p h => by
      rw [c6, ite_eq_right fun c => h (about p c.1 c.2)], fun _ => right _ c6⟩
  · exact .same (c1.trans l) (c6.trans e) fun h => by rw [c5] at h; cases h

theorem step_does (g : s.stage ≠ .closed → s.layout.good = true) (ask : Ask) :
    Does s ask (step room s ask) := by
  cases ask with
  | ram a n =>
    unfold step
    dsimp only
    split
    next n0 =>
      exact .same rfl rfl fun _ p h1 h2 => by subst n0; unfold inside at h1 h2; dsimp only at *; omega
    next n0 =>
    split
    · exact .same rfl rfl nofun
    split
    · exact .same rfl rfl nofun
    split
    · exact .same rfl rfl nofun
    split
    · exact .same rfl rfl nofun
    refine .change rfl rfl (fun p h1 h2 => ⟨n0, ?_⟩) fun s1 h p h1 h2 => by rw [h, ite_eq_left ⟨h1, h2⟩]
    unfold inside at h1 h2; unfold touched; dsimp only at *; omega
  | hide a n =>
    unfold step
    dsimp only
    split
    · exact .same rfl rfl fun _ => trivial
    next n0 =>
    split
    · exact .same rfl rfl nofun
    split
    · exact .same rfl rfl nofun
    exact .change rfl rfl (fun p h1 h2 => ⟨n0, h1, by omega⟩) fun s1 h => trivial
  | place a n =>
    unfold step State.place
    dsimp only
    split
    · exact .same rfl rfl nofun
    next t =>
    have g := g fun h => t (.inr h)
    unfold Layout.good at g
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g
    split
    · exact .same rfl rfl nofun
    split
    · exact .same rfl rfl nofun
    next y =>
    split
    · exact .same rfl rfl nofun
    next z =>
    split
    rotate_left
    · exact .same rfl rfl nofun
    rw [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true, Bool.not_eq_false'] at z
    obtain ⟨z1, z2⟩ := z
    unfold meet at z1
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at z1
    refine ⟨rfl, fun h => absurd rfl h, fun p h => ?_, fun _ => ⟨by omega, fun p h1 h2 => ?_⟩⟩
    · unfold About at h
      simp only [State.fill]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · refine ⟨?_, by omega⟩
      simp only [State.fill]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact of_decide_eq_true (every_iff.mp z2 p h1 h2)
  | device a n least align =>
    unfold step
    dsimp only
    split
    · exact .same rfl rfl nofun
    split
    next f => exact .same rfl rfl fun h => absurd h f
    next f =>
    split
    · exact .same rfl rfl nofun
    have f := Classical.not_not.mp f
    unfold State.fit at f
    split at f
    · cases f
    next n1 =>
    exact .change rfl rfl (fun p h1 h2 => ⟨by omega, h1, h2⟩) fun s1 h =>
      ⟨by omega, by omega, by omega, fun p h1 h2 => by rw [h, ite_eq_left ⟨h1, h2⟩]⟩
  | divide a n =>
    unfold step
    dsimp only
    split
    · exact .same rfl rfl nofun
    split
    · exact .same rfl rfl nofun
    · exact .same rfl rfl fun _ => trivial
  | permit a n use =>
    unfold step
    dsimp only
    split
    · exact .same rfl rfl nofun
    split
    · exact .same rfl rfl nofun
    next f =>
    rw [Bool.not_eq_true, Bool.not_eq_false'] at f
    unfold State.programs at f
    simp only [Bool.and_eq_true, decide_eq_true_eq] at f
    exact .change rfl rfl (fun p h1 h2 => ⟨f.1.1.1.1, h1, h2⟩) fun s1 h =>
      ⟨f.1.1.1.1, fun p h1 h2 => by rw [h, ite_eq_left ⟨h1, h2⟩]⟩

/-- There is a table left for what was divided. -/
theorem permit_fits {a n : Nat} {use : Use} (c1 : Cut (whole s.regions) (a / 4096))
    (c2 : Cut (whole s.regions) (a / 4096 + n)) : (step room s (.permit a n use)).2 ≠ .full := by
  unfold step
  dsimp only
  split
  · nofun
  split
  · nofun
  unfold State.change
  dsimp only
  split
  · nofun
  have : cuts room s.regions [a / 4096, a / 4096 + n] = (s.regions, true) := by
    simp only [cuts, cut_again c1, cut_again c2, ite_true]
  rw [this, ite_eq_left rfl]; nofun

end LeanBoot.Core.Mapping

/-!
# Page mapping: the promises are kept

The linked calls as the machine that `LeanBoot.Mapping.Promise` is about.
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping

/-! ## The core as a machine -/

/-- A number fits in a word. -/
abbrev Fits (n : Nat) : Prop := n < 2 ^ 64

/-- A call in words. There is none if a number does not fit, or if a program's memory is not
whole pages. -/
def act : Call → Option Act
  | .ram r => if Fits r.start ∧ Fits r.length then
      some (.ram (.ofNat r.start) (.ofNat r.length)) else none
  | .hide r => if Fits r.start ∧ Fits r.length then
      some (.hide (.ofNat r.start) (.ofNat r.length)) else none
  | .place r => if Fits r.start ∧ Fits r.length then
      some (.place (.ofNat r.start) (.ofNat r.length)) else none
  | .device r least align => if (Fits r.start ∧ Fits r.length) ∧ Fits least ∧ Fits align then
      some (.device (.ofNat r.start) (.ofNat r.length) (.ofNat least) (.ofNat align)) else none
  | .divide r => if (Fits r.start ∧ Fits r.length) ∧ r.length % 4096 = 0 then
      some (.divide (.ofNat r.start) (.ofNat (r.length / 4096))) else none
  | .permit r use => if (Fits r.start ∧ Fits r.length) ∧ r.length % 4096 = 0 then
      some (.permit (.ofNat r.start) (.ofNat (r.length / 4096)) use) else none

/-- The answer to a call from its number. -/
def replyOf (n : UInt64) : Reply := if n = 0 then .done else if n = 3 then .full else .refused

theorem replyOf_num (a : Answer) : replyOf (answerNum a) = a.reply := by cases a <;> decide

/-- The page tables that run: the words that the core and its caller share, and where they are.
Each step is a linked call, and then what is left to the caller. For a call that cannot be said
in words there is nothing to run. -/
noncomputable def tables (c : Sizes) : Machine where
  State := Nat × Mem c.words
  start fw s := ∃ (p : Parts) (earlier : Nat → UInt64),
    fw = firmware p.layout ∧ s = (p.base.toNat, p.begin (c.mem earlier))
  step s call := match act call with
    | some a => ((s.1, carry (a.run s.2)), replyOf ((a.run s.2).read 0))
    | none => (s, .refused)
  memory s := memoryOf s.1 s.2
  root s := s.1 + 12288
  between s call := match act call with
    | some a => memoryOf s.1 (a.run s.2)
    | none => memoryOf s.1 s.2
  usable s r need := r.length = 0 || Fits r.start && Fits r.length &&
    ((Act.usable (.ofNat r.start) (.ofNat r.length) need).run s.2).read 0 = 0
  apart s r least align := (Fits r.start && Fits r.length && Fits least && Fits align) &&
    ((Act.apart (.ofNat r.start) (.ofNat r.length) (.ofNat least) (.ofNat align)).run s.2).read 0 = 0

/-- The calls in the words of the promises, beside those of the specification. -/
inductive Alike : List (Call × Reply) → List (Ask × Answer) → Prop where
  /-- None yet. -/
  | nil : Alike [] []
  /-- One that was made. -/
  | made {h h'} (ask : Ask) (x : Answer) : Alike h h' →
      Alike ((said ask, x.reply) :: h) ((ask, x) :: h')
  /-- One that could not be said in words. -/
  | not {h h'} (call : Call) : act call = none → Alike h h' → Alike ((call, .refused) :: h) h'

theorem Alike.done {h h'} (e : Alike h h') {c : Call} (hc : (c, .done) ∈ h) :
    ∃ ask, said ask = c ∧ (ask, .done) ∈ h' := by
  induction e with
  | nil => cases hc
  | made ask x _ ih =>
    rcases List.mem_cons.mp hc with e | hc
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact ⟨ask, e1.symm, by rw [reply_done.mp e2.symm]; exact List.mem_cons_self⟩
    · obtain ⟨a, e, m⟩ := ih hc
      exact ⟨a, e, List.mem_cons_of_mem _ m⟩
  | not call _ _ ih =>
    exact ih ((List.mem_cons.mp hc).resolve_left fun e => by cases (Prod.mk.inj e).2)

theorem Alike.back {h h'} (e : Alike h h') {ask : Ask} {x : Answer} (hc : (ask, x) ∈ h') :
    (said ask, x.reply) ∈ h := by
  induction e with
  | nil => cases hc
  | made ask x _ ih =>
    rcases List.mem_cons.mp hc with e | hc
    · cases e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hc)
  | not _ _ _ ih => exact List.mem_cons_of_mem _ (ih hc)

theorem Alike.last {h h'} (e : Alike h h') (a : Nat) :
    lastUse a h = lastUse a (h'.map fun y => (said y.1, y.2.reply)) := by
  induction e with
  | nil => rfl
  | made ask x _ ih =>
    rw [List.map_cons]
    unfold lastUse
    split <;> simp_all
  | not call _ _ ih => rw [lastUse_other (fun _ _ _ h => by cases h)]; exact ih

theorem Alike.ram {h h'} (e : Alike h h') {r : Span} {y : Reply} (hc : (.ram r, y) ∈ h)
    (f : Fits r.start ∧ Fits r.length) : ∃ x, (Ask.ram r.start r.length, x) ∈ h' := by
  induction e with
  | nil => cases hc
  | made ask x _ ih =>
    rcases List.mem_cons.mp hc with e | hc
    · refine ⟨x, ?_⟩
      have e := (Prod.mk.inj e).1
      cases ask <;> cases e
      exact List.mem_cons_self
    · obtain ⟨a, m⟩ := ih hc; exact ⟨a, List.mem_cons_of_mem _ m⟩
  | not call n _ ih =>
    refine ih ((List.mem_cons.mp hc).resolve_left fun e => ?_)
    rw [← (Prod.mk.inj e).1] at n
    simp only [act, ite_eq_left f] at n
    cases n

theorem nat_fits {n : Nat} (h : Fits n) : (UInt64.ofNat n).toNat = n := ofNat_small h

/-- What a call in words asks for. -/
theorem act_ask {call : Call} {a : Act} (h : act call = some a) :
    ∃ ask, a.ask = some ask ∧ said ask = call := by
  have page : ∀ r : Span, Fits r.length → r.length % 4096 = 0 →
      (UInt64.ofNat (r.length / 4096)).toNat * 4096 = r.length := fun r h h' => by
    rw [nat_fits (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]; omega
  cases call <;> simp only [act, Option.ite_none_right_eq_some, Option.some.injEq] at h <;>
    obtain ⟨f, rfl⟩ := h <;> refine ⟨_, rfl, ?_⟩
  · simp only [said, nat_fits f.1, nat_fits f.2]
  · simp only [said, nat_fits f.1, nat_fits f.2]
  · simp only [said, nat_fits f.1, nat_fits f.2]
  · simp only [said, nat_fits f.1.1, nat_fits f.1.2, nat_fits f.2.1, nat_fits f.2.2]
  · simp only [said, nat_fits f.1.1, page _ f.1.2 f.2]
  · simp only [said, nat_fits f.1.1, page _ f.1.2 f.2]

/-- What is known of the machine after any calls. -/
structure Known (c : Sizes) (fw : Firmware) (h : List (Call × Reply)) (s : Nat × Mem c.words)
    (sp : State) (h' : List (Ask × Answer)) : Prop where
  /-- The words say what the specification says. -/
  holding : Holding s.2 s.1 sp h'
  /-- The calls are the same. -/
  alike : Alike h h'
  /-- So is the firmware. -/
  same : fw = firmware sp.layout

/-- What one more call does. -/
theorem Known.more {c : Sizes} {fw : Firmware} {h : List (Call × Reply)} {s : Nat × Mem c.words}
    {sp : State} {h' : List (Ask × Answer)} (k : Known c fw h s sp h') (call : Call) :
    (∃ ask, said ask = call ∧ ((tables c).step s call).2 = (step (room c.words) sp ask).2.reply ∧
      Known c fw ((call, ((tables c).step s call).2) :: h) ((tables c).step s call).1
        (step (room c.words) sp ask).1 ((ask, (step (room c.words) sp ask).2) :: h')) ∨
    (act call = none ∧ (tables c).step s call = (s, .refused)) := by
  cases e : act call with
  | none => exact .inr ⟨rfl, by simp only [tables, e]⟩
  | some a =>
    obtain ⟨ask, e1, e2⟩ := act_ask e
    have d := a.did k.holding
    have r := d.reads
    have hh := d.holding
    unfold Act.reads Act.right at r
    unfold Act.next at hh
    rw [e1] at r hh
    have r := Sum.inl.inj r
    have st : (tables c).step s call =
        ((s.1, carry (a.run s.2)), (step (room c.words) sp ask).2.reply) := by
      simp only [tables, e]
      rw [r, replyOf_num]
    refine .inl ⟨ask, e2, by rw [st], ?_⟩
    rw [st, ← e2]
    exact ⟨hh, .made _ _ k.alike,
      k.same.trans (by rw [(step_does k.holding.1.good.layout ask).layout])⟩

theorem known {c : Sizes} {fw : Firmware} {h : List (Call × Reply)} {s : (tables c).State}
    (a : (tables c).After fw h s) : ∃ sp h', Known c fw h s sp h' := by
  induction a with
  | start e =>
    obtain ⟨p, earlier, rfl, rfl⟩ := e
    exact ⟨_, _, (start_did c.enough p _).1, .nil, rfl⟩
  | step call _ ih =>
    obtain ⟨sp, h', k⟩ := ih
    rcases k.more call with ⟨ask, -, -, k'⟩ | ⟨n, e⟩
    · exact ⟨_, _, k'⟩
    · rw [e]; exact ⟨sp, h', k.holding, .not _ n k.alike, k.same⟩

/-! ## The promises -/

theorem shown_found {a : Access} {x y : Nat} {r : Rights} :
    a.shown x = .found y r ↔ a.rights = some r ∧ x = y := by
  unfold Access.shown
  cases a.rights with
  | none => exact ⟨nofun, fun h => by cases h.1⟩
  | some q => simp [and_comm]

theorem shown_meets {a : Access} {x : Nat} {need : Need} :
    (∃ r, a.shown x = .found x r ∧ need.met r = true) ↔ a.meets need = true := by
  unfold Access.meets
  constructor
  · rintro ⟨r, h, m⟩; rw [(shown_found.mp h).1]; exact m
  · cases e : a.rights with
    | none => nofun
    | some q => exact fun h => ⟨q, shown_found.mpr ⟨e, rfl⟩, h⟩

theorem rights_memory {a : Access} {r : Rights} (h : a.rights = some r) :
    a ≠ .nothing ∧ (r.device = true ↔ a = .device) := by
  cases a <;> cases h <;> simp [Use.rights]

theorem rights_open {a : Access} {r : Rights} (h : a.rights = some r) (h1 : r.written = true)
    (h2 : r.executed = true) : a = .open := by
  cases a <;> cases h <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

theorem rights_use (use : Use) : (access use).rights = some use.rights := by cases use <;> rfl

theorem reply_full {x : Answer} : x.reply = .full ↔ x = .full := by cases x <;> decide

theorem said_ram {ask : Ask} {r : Span} (h : said ask = .ram r) : ask = .ram r.start r.length := by
  cases ask <;> cases h; rfl

theorem said_hide {ask : Ask} {r : Span} (h : said ask = .hide r) :
    ask = .hide r.start r.length := by
  cases ask <;> cases h; rfl

theorem said_place {ask : Ask} {r : Span} (h : said ask = .place r) :
    ask = .place r.start r.length := by
  cases ask <;> cases h; rfl

theorem said_device {ask : Ask} {r : Span} {least align : Nat}
    (h : said ask = .device r least align) : ask = .device r.start r.length least align := by
  cases ask <;> cases h; rfl

theorem said_divide {ask : Ask} {r : Span} (h : said ask = .divide r) :
    ∃ n, ask = .divide r.start n ∧ r.length = n * 4096 := by
  cases ask <;> cases h; exact ⟨_, rfl, rfl⟩

theorem said_permit {ask : Ask} {r : Span} {use : Use} (h : said ask = .permit r use) :
    ∃ n, ask = .permit r.start n use ∧ r.length = n * 4096 := by
  cases ask <;> cases h; exact ⟨_, rfl, rfl⟩

section

variable {c : Sizes} {fw : Firmware} {h : List (Call × Reply)} {s : (tables c).State} {sp : State}
  {h' : List (Ask × Answer)}

theorem Known.finds (k : Known c fw h s sp h') (a : Nat) :
    (tables c).finds s a = (sp.access (a / 4096)).shown a := k.holding.finds a

/-- What a call that was made does. -/
theorem Known.does (k : Known c fw h s sp h') (call : Call) :
    (∃ ask, said ask = call ∧ ∃ x : State × Answer, x = step (room c.words) sp ask ∧
      ((tables c).step s call).2 = x.2.reply ∧ Does sp ask x ∧
      ∀ a, (tables c).finds ((tables c).step s call).1 a = (x.1.access (a / 4096)).shown a) ∨
    (tables c).step s call = (s, .refused) := by
  rcases k.more call with ⟨ask, e, r, k'⟩ | ⟨-, e⟩
  · exact .inl ⟨ask, e, _, rfl, r, step_does k.holding.1.good.layout ask, k'.finds⟩
  · exact .inr e

/-- The pages a call is about are those of its range. -/
theorem about_target (e : fw = firmware sp.layout) {ask : Ask} {a : Nat}
    (n : ¬ Touches ((said ask).target fw) a) : ¬ About sp (a / 4096) ask := by
  intro x
  apply n
  subst e
  cases ask with
  | ram b k => exact (touches_iff x.1).mpr x.2
  | hide b k => exact (touches_iff x.1).mpr x.2
  | device b k _ _ => exact (touches_iff x.1).mpr x.2
  | place b k => exact touches_pages.mpr x
  | divide b k => exact x.elim
  | permit b k use =>
    obtain ⟨x0, x1, x2⟩ := x
    refine (touches_iff (by omega)).mpr ?_
    unfold touched; dsimp only; omega

end

theorem tables_kept (c : Sizes) : LeanBoot.Mapping.Promise (tables c) where
  same_address fw h s r a := by
    obtain ⟨sp, h', k⟩ := known r
    rw [k.finds]
    unfold Access.shown
    cases (sp.access (a / 4096)).rights with
    | none => exact .inl rfl
    | some r => exact .inr ⟨r, rfl⟩
  never_both fw h s r a q f h1 h2 := by
    obtain ⟨sp, h', k⟩ := known r
    rw [k.finds] at f
    have o := rights_open (shown_found.mp f).1 h1 h2
    rw [k.alike.last]; exact k.holding.2.opened a o
  memory_is_ram fw h s r a q f d := by
    obtain ⟨sp, h', k⟩ := known r
    rw [k.finds] at f
    obtain ⟨n, z⟩ := rights_memory (shown_found.mp f).1
    obtain ⟨b, l, hm, y⟩ := k.holding.2.mapped _ n fun e => by rw [z.mpr e] at d; cases d
    exact ⟨⟨b, l⟩, k.alike.back hm, covers_iff.mpr y⟩
  devices_apart fw h s r a q f d := by
    obtain ⟨sp, h', k⟩ := known r
    rw [k.finds] at f
    obtain ⟨⟨b, l, least, align, hm, l0, y⟩, x1, x2⟩ :=
      k.holding.2.device _ ((rights_memory (shown_found.mp f).1).2.mp d)
    refine ⟨⟨⟨b, l⟩, least, align, k.alike.back hm, (touches_iff l0).mpr y⟩, fun range hr t => ?_, ?_⟩
    · obtain ⟨ask, e, hm⟩ := k.alike.done hr
      rw [said_ram e] at hm
      have l0 : range.length ≠ 0 := fun h => by
        obtain ⟨_, l⟩ := range; subst h; exact touches_none t
      exact x1 _ _ hm l0 ((touches_iff l0).mp t)
    · rw [k.same]; exact fun t => x2 (touches_pages.mp t)
  hidden_kept fw h s r range hr a t q f := by
    obtain ⟨sp, h', k⟩ := known r
    rw [k.finds] at f
    obtain ⟨ask, e, hm⟩ := k.alike.done hr
    rw [said_hide e] at hm
    have l0 : range.length ≠ 0 := fun h => by
      obtain ⟨_, l⟩ := range; subst h; exact touches_none t
    obtain ⟨t1, t2⟩ := (touches_iff l0).mp t
    obtain ⟨n, z⟩ := rights_memory (shown_found.mp f).1
    exact z.mpr ((k.holding.2.hidden _ _ hm l0 _ t1 t2).resolve_left n)
  firmware_kept fw h s r tree hr a w := by
    obtain ⟨sp, h', k⟩ := known r
    rw [k.finds]
    obtain ⟨ask, e, hm⟩ := k.alike.done hr
    rw [said_place e] at hm
    obtain ⟨-, g, acc⟩ := k.holding.2.placed (.inr ⟨_, _, hm⟩)
    unfold Layout.good at g
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g
    have fw' := k.same
    subst fw'
    unfold firmware Span.Holds at *
    dsimp only at *
    rw [acc _ (by omega) (by omega)]
    refine ⟨fun g => ?_, fun g => ?_, fun g => ?_, fun g1 g2 g3 => ?_⟩
    · rw [ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  tree_readable fw h s tree r d a w := by
    obtain ⟨sp, h', k⟩ := known r
    rcases k.does (.place tree) with ⟨ask, e, x, -, e2, y, f⟩ | e
    · rw [f]
      rw [e2] at d
      have rt := y.right (reply_done.mp d)
      rw [said_place e] at rt
      obtain ⟨n0, rt⟩ := rt
      obtain ⟨t1, t2⟩ := (touches_iff (a := tree.start) n0).mp ⟨a, w, rfl⟩
      obtain ⟨u, v⟩ := rt _ t1 t2
      rw [u, k.same]
      refine ⟨rfl, fun z => v ?_⟩
      unfold firmware Span.Holds at z; dsimp only at z; omega
    · rw [e] at d; cases d
  does_right fw h s call r d a := by
    obtain ⟨sp, h', k⟩ := known r
    rcases k.does call with ⟨ask, e, x, -, e2, y, f⟩ | e
    · rw [e2] at d
      have rt := y.right (reply_done.mp d)
      subst e
      cases ask with
      | ram b n =>
        intro z
        rw [f, rt _ (covers_iff.mp z).1 (covers_iff.mp z).2]; rfl
      | hide b n => exact trivial
      | place b n => exact trivial
      | device b n least align =>
        obtain ⟨n0, r1, r2, r3⟩ := rt
        refine ⟨r1, r2, fun z => ?_⟩
        obtain ⟨t1, t2⟩ := (touches_iff n0).mp ⟨a, z, rfl⟩
        rw [f, r3 _ t1 t2]; rfl
      | divide b n => exact trivial
      | permit b n use =>
        intro z
        unfold Span.Holds at z
        obtain ⟨al, rt⟩ := rt
        dsimp only at z
        rw [f, rt _ (by omega) (by omega)]
        exact shown_found.mpr ⟨rights_use use, rfl⟩
    · rw [e] at d; cases d
  others_unchanged fw h s call r a n := by
    obtain ⟨sp, h', k⟩ := known r
    rcases k.does call with ⟨ask, e, x, -, e2, y, f⟩ | e
    · subst e
      rw [f, k.finds, y.others _ (about_target k.same n)]
    · rw [e]
  refused_unchanged fw h s call r d a := by
    obtain ⟨sp, h', k⟩ := known r
    rcases k.does call with ⟨ask, e, x, -, e2, y, f⟩ | e
    · rw [e2] at d
      rw [f, k.finds, y.refused fun e => d (reply_done.mpr e)]
    · rw [e]
  divided_fits fw h s range use r hr := by
    obtain ⟨sp, h', k⟩ := known r
    obtain ⟨ask, e, hm⟩ := k.alike.done hr
    obtain ⟨n, rfl, l⟩ := said_divide e
    obtain ⟨c1, c2⟩ := k.holding.2.divided _ _ hm
    rcases k.does (.permit range use) with ⟨ask, e, x, ex, e2, -, -⟩ | e
    · obtain ⟨n', rfl, l'⟩ := said_permit e
      have : n' = n := by omega
      subst this
      rw [e2, ex]
      exact fun h => permit_fits c1 c2 (reply_full.mp h)
    · rw [e]; nofun
  usable_right fw h s range need r inside_ := by
    obtain ⟨sp, h', k⟩ := known r
    simp only [k.finds, shown_meets]
    unfold Span.Inside at inside_
    simp only [tables, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases l0 : range.length = 0
    · exact ⟨fun _ a w => by unfold Span.Holds at w; omega, fun _ => .inl l0⟩
    have high : (∀ a, range.Holds a → (sp.access (a / 4096)).meets need = true) →
        (range.start + range.length - 1) / 4096 < 2 ^ 27 := fun h => by
      refine Nat.lt_of_not_le fun g => ?_
      have := h (range.start + range.length - 1) (by unfold Span.Holds; omega)
      rw [k.holding.1.good.high _ g] at this
      cases this
    by_cases l1 : range.length < 2 ^ 64
    rotate_left
    · refine ⟨fun h => absurd (h.resolve_left l0).1.2 l1, fun h => ?_⟩
      have := high h; omega
    have f1 : Fits range.start := by omega
    have d := (Act.did k.holding (.usable (.ofNat range.start) (.ofNat range.length) need)).reads
    have d := Sum.inr.inj d
    rw [Bool.eq_iff_iff, decide_eq_true_eq] at d
    rw [d]
    unfold Act.answer State.usable
    simp only [nat_fits f1, nat_fits l1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      every_iff, l0, false_or, f1, l1, true_and, inside_]
    unfold touched limit
    dsimp only
    constructor
    · intro h a w
      unfold Span.Holds at w
      exact h.2 _ (by omega) (by omega)
    · intro h
      refine ⟨by have := high h; omega, fun p p1 p2 => ?_⟩
      by_cases g : range.start / 4096 = p
      · have := h range.start (by unfold Span.Holds; omega)
        rwa [g] at this
      · have := h (p * 4096) (by unfold Span.Holds; omega)
        rwa [Nat.mul_div_cancel _ (by decide)] at this
  apart_right fw h s range least align r d := by
    obtain ⟨sp, h', k⟩ := known r
    simp only [tables, Bool.and_eq_true, decide_eq_true_eq] at d
    obtain ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, d⟩ := d
    have e := Sum.inr.inj (Act.did k.holding (.apart (.ofNat range.start) (.ofNat range.length)
      (.ofNat least) (.ofNat align))).reads
    rw [Bool.eq_iff_iff, decide_eq_true_eq] at e
    replace e := e.mp d
    unfold Act.answer State.apart State.fit at e
    simp only [nat_fits f1, nat_fits f2, nat_fits f3, nat_fits f4, Bool.and_eq_true,
      decide_eq_true_eq] at e
    obtain ⟨open_, e⟩ := e
    split at e
    · cases e
    next n1 =>
    split at e
    · cases e
    split at e
    · cases e
    next n3 =>
    rw [Bool.or_eq_true, List.any_eq_true, not_or] at n3
    obtain ⟨g, q⟩ := n3
    unfold meet at g q
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g q
    refine ⟨by omega, by omega, fun a t => ?_⟩
    have t := (touches_iff (a := range.start) (n := range.length) (by omega)).mp t
    refine ⟨fun u => ?_, fun ram reply hm l1 l2 u => ?_⟩
    · rw [k.same] at u
      have := touches_pages.mp u
      omega
    · have l0 : ram.length ≠ 0 := fun h => by
        obtain ⟨_, l⟩ := ram; subst h; exact touches_none u
      unfold Span.Inside at l2
      obtain ⟨x, hx⟩ := k.alike.ram hm ⟨by unfold Fits; omega, l1⟩
      have := (k.holding.2.told _ _ x hx l0 l2).resolve_right fun h => open_ h.1
      have := (touches_iff (a := ram.start) l0).mp u
      exact q ⟨_, ‹_ ∈ sp.ram›, by omega⟩
  stores_gentle fw h s call r a ha place hp := by
    obtain ⟨sp, h', k⟩ := known r
    simp only [tables] at hp ⊢
    cases e : act call with
    | none => exact .inl rfl
    | some x => exact (x.did k.holding).soft a ha place hp

/-- The size that the firmware uses. -/
def Sizes.firmware : Sizes := ⟨UInt64.ofNat (1536 + 512 * Spec.Mapping.tables), by decide⟩

end LeanBoot.Core.Mapping

-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Mapping.Acts

/-!
# Page mapping: the promises are kept

First the linked calls beside the specification, after any calls before them. Then the same
calls as the machine that `LeanBoot.Mapping.Promise` is about.
-/

namespace LeanBoot.Core.Mapping

open LeanBoot.Mapping LeanBoot.Spec.Mapping

/-! ## Beside the specification -/

/-- How much memory the firmware keeps for the tables. -/
structure Sizes where
  /-- In words. -/
  words : UInt64
  /-- There is room for one table, all ranges of RAM and the rows. -/
  enough : 2048 ≤ words.toNat

/-- The words before anything was done. -/
def Sizes.mem (c : Sizes) (earlier : Nat → UInt64) : Mem c.words :=
  ⟨Array.ofFn fun i : Fin c.words.toNat => earlier i, by simp, by have := c.enough; omega, 0⟩

/-- What was done with the words so far. -/
structure Life where
  /-- What they held before. -/
  earlier : Nat → UInt64
  /-- What the first call was given. -/
  parts : Parts
  /-- The calls since then. -/
  acts : List Act

/-- The words after all the calls, each followed by what is left to the caller. -/
noncomputable def Life.now (l : Life) (c : Sizes) : Mem c.words :=
  l.acts.foldl (fun m a => carry (a.run m)) (l.parts.begin (c.mem l.earlier))

/-- The state that they should lead to. -/
def Life.leads (l : Life) (room : Nat) : State :=
  l.acts.foldl (Act.next room) (fresh l.parts.base.toNat l.parts.layout)

theorem acts_right {w : UInt64} {base : Nat} (l : List Act) : ∀ {m : Mem w} {s : State} {h},
    Holding m base s h →
    ∃ h', Holding (l.foldl (fun m a => carry (a.run m)) m) base (l.foldl (Act.next (room w)) s) h' := by
  induction l with
  | nil => exact fun k => ⟨_, k⟩
  | cons a l ih => exact fun k => ih (a.did k).holding

theorem Life.right (l : Life) (c : Sizes) :
    ∃ h, Holding (l.now c) l.parts.base.toNat (l.leads (room c.words)) h :=
  acts_right _ (start_did c.enough _ _).1

/-- What the processor finds for each address. -/
noncomputable def seen {w : UInt64} (m : Mem w) (base : Nat) (address : Nat) : Walk :=
  walk (memoryOf base m) (base + 12288) address

/-- What it should find. -/
def shows (s : State) (address : Nat) : Walk := (s.access (address / 4096)).shown address

/-- The eight linked calls after the first: one more of them after a whole life. Compared are what
the caller reads, and what the processor finds for every address once the new tables are joined. -/
noncomputable def caller : LeanBoot.Core Sizes (Life × Act) ((UInt64 ⊕ Bool) × (Nat → Walk)) where
  specification c x := (x.2.right (room c.words) (x.1.leads (room c.words)),
    shows (x.2.next (room c.words) (x.1.leads (room c.words))))
  running c x := (x.2.reads (x.2.run (x.1.now c)),
    seen (carry (x.2.run (x.1.now c))) x.1.parts.base.toNat)
  rounds c x := (x.2.run (x.1.now c)).rounds - (x.1.now c).rounds
  budget _ := 647722

/-- The linked call `lean_boot_mapping_start`, whatever the words held. -/
noncomputable def starter : LeanBoot.Core Sizes ((Nat → UInt64) × Parts) (UInt64 × (Nat → Walk)) where
  specification _ _ := (0, fun _ => .fault)
  running c x := ((x.2.begin (c.mem x.1)).read 0, seen (x.2.begin (c.mem x.1)) x.2.base.toNat)
  rounds c x := (x.2.begin (c.mem x.1)).rounds
  budget _ := 512

theorem caller_kept : caller.Promise where
  equal c x := by
    obtain ⟨h, k⟩ := x.1.right c
    have d := x.2.did k
    exact Prod.ext d.reads (funext d.holding.finds)
  bounded c x := by
    obtain ⟨h, k⟩ := x.1.right c
    have := (x.2.did k).rounds
    simp only [caller]; omega

theorem starter_kept : starter.Promise where
  equal c x := by
    obtain ⟨k, z, -⟩ := start_did c.enough x.2 (c.mem x.1)
    exact Prod.ext z (funext k.finds)
  bounded c x := by
    obtain ⟨-, -, r⟩ := start_did c.enough x.2 (c.mem x.1)
    exact Nat.le_of_eq (r.trans (Nat.zero_add _))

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

-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Loader.Opened
import LeanBoot.DeviceTree.Refinement.Linked

/-!
# Program loader: the core keeps its promises

`opener` and `goer` are the two linked calls beside their specification, and `plan` is what
the firmware carries out, made by the running code: the parts to copy, and the words to
relocate, asked for one by one.
-/

namespace LeanBoot.Core.Loader

open LeanBoot.Spec.Loader (Cursor Next Part Program Refusal steps)
open LeanBoot.Core.DeviceTree (bytes input input_view)
open Rows

/-- How much memory the caller hands over. -/
structure Sizes where
  /-- The bytes of the file. -/
  file : UInt64
  /-- The words for the answer. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat

/-- The words as the caller left them: anything at all. -/
def Sizes.mem (s : Sizes) (earlier : Nat → UInt64) : Mem s.words :=
  ⟨Array.ofFn fun i : Fin s.words.toNat => earlier i, by simp, s.enough, 0⟩

/-- The linked call `lean_boot_loader_open` beside its specification. Its input is the file
and what the words held before. -/
noncomputable def opener :
    LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64)) (Except Refusal Program) where
  specification s i := Spec.Loader.opened (room s.words) (bytes s.file.toNat i.1)
  running s i := outcome (openCall s.file s.words (input s.file i.1) (s.mem i.2))
  rounds s i := (openCall s.file s.words (input s.file i.1) (s.mem i.2)).rounds
  budget s := room s.words

/-- The words after a file is opened and `calls` more words to relocate are asked for. -/
def after (s : Sizes) (t : Input s.file) (m : Mem s.words) : (calls : Nat) → Mem s.words
  | 0 => openCall s.file s.words t m
  | calls + 1 => nextCall s.file s.words t (after s t m calls)

/-- The linked call `lean_boot_loader_next` beside its specification. Its input is the file,
what the words held before it was opened, and how many calls were made since. After a refused
file there is nothing to relocate. -/
noncomputable def goer :
    LeanBoot.Core Sizes (((Nat → UInt8) × (Nat → UInt64)) × Nat) Next where
  specification s i :=
    match Spec.Loader.opened (room s.words) (bytes s.file.toNat i.1.1) with
    | .ok p => steps (bytes s.file.toNat i.1.1) p.pages i.2 p.relocations
    | .error _ => .finished
  running s i := shown (after s (input s.file i.1.1) (s.mem i.1.2) (i.2 + 1))
  rounds s i := (after s (input s.file i.1.1) (s.mem i.1.2) (i.2 + 1)).rounds -
    (after s (input s.file i.1.1) (s.mem i.1.2) i.2).rounds
  budget s := s.file.toNat + 1

theorem opener_kept : opener.Promise where
  equal s i := by
    have := (open_did (input s.file i.1) (s.mem i.2)).right
    rw [input_view] at this
    exact this
  bounded s i := by
    have := (open_did (input s.file i.1) (s.mem i.2)).rounds
    exact Nat.le_trans this (Nat.le_of_eq (Nat.zero_add _))

/-- What stays true from call to call. -/
theorem after_did (s : Sizes) (t : Input s.file) (m : Mem s.words) : ∀ calls,
    Sane s.file.toNat (cursor (after s t m calls)) ∧
      ((after s t m calls).read 1).toNat ≤ 2 ^ 20 ∧
      (after s t m calls).read 1 = (after s t m 0).read 1 ∧
      shown (after s t m (calls + 1)) =
        steps t.view ((after s t m 0).read 1).toNat calls (cursor (after s t m 0)) ∧
      (after s t m (calls + 1)).rounds ≤ (after s t m calls).rounds + s.file.toNat + 1 := by
  have o := open_did t m
  have next_ : ∀ calls, Sane s.file.toNat (cursor (after s t m calls)) →
      ((after s t m calls).read 1).toNat ≤ 2 ^ 20 →
      Walked (after s t m calls) (after s t m (calls + 1)) t.view (Spec.Loader.next t.view
        ((after s t m calls).read 1).toNat (cursor (after s t m calls))) :=
    fun calls h p => walk_did t h p
  -- The answers from any call on are the steps from where it left off.
  have goes : ∀ calls, Sane s.file.toNat (cursor (after s t m calls)) ∧
      ((after s t m calls).read 1).toNat ≤ 2 ^ 20 ∧
      (after s t m calls).read 1 = (after s t m 0).read 1 ∧
      ∀ k, steps t.view ((after s t m 0).read 1).toNat (calls + k) (cursor (after s t m 0)) =
        steps t.view ((after s t m 0).read 1).toNat k (cursor (after s t m calls)) := by
    intro calls
    induction calls with
    | zero => exact ⟨o.sane, o.few, rfl, fun k => by rw [Nat.zero_add]⟩
    | succ calls ih =>
      obtain ⟨sane, few, same, e⟩ := ih
      have d := next_ calls sane few
      refine ⟨d.sane, by rw [d.pages]; exact few, d.pages.trans same, fun k => ?_⟩
      rw [show calls + 1 + k = calls + (k + 1) by omega, e]
      rw [same] at d
      have stays := d.stays
      have shows := d.shows
      rw [same] at stays
      generalize hx : Spec.Loader.next t.view ((after s t m 0).read 1).toNat
        (cursor (after s t m calls)) = x at shows stays
      cases x with
      | word o c =>
        rw [shows.2.2]
        simp only [steps, hx]
      | finished =>
        rw [Spec.Loader.steps_last hx (by simp), Spec.Loader.steps_last (stays (by simp) _)
          (by simp)]
      | malformed =>
        rw [Spec.Loader.steps_last hx (by simp), Spec.Loader.steps_last (stays (by simp) _)
          (by simp)]
  intro calls
  obtain ⟨sane, few, same, e⟩ := goes calls
  have d := next_ calls sane few
  refine ⟨sane, few, same, ?_, d.rounds⟩
  rw [d.shows.eq, same]
  exact (e 0).symm

theorem goer_kept : goer.Promise where
  equal s i := by
    obtain ⟨-, -, -, e, -⟩ := after_did s (input s.file i.1.1) (s.mem i.1.2) i.2
    have o := open_did (input s.file i.1.1) (s.mem i.1.2)
    rw [input_view] at e o
    simp only [goer]
    rw [e]
    rw [← o.right]
    show steps _ ((openProgram _ _).read 1).toNat _ (cursor (openProgram _ _)) = _
    unfold outcome
    by_cases z : (openProgram (input s.file i.1.1) (s.mem i.1.2)).read 0 = 0
    · rw [ite_eq_left z]
    · rw [ite_eq_right z, o.none_ z]
      exact Spec.Loader.steps_last (by rfl) (by simp) _
  bounded s i := by
    obtain ⟨-, -, -, -, r⟩ := after_did s (input s.file i.1.1) (s.mem i.1.2) i.2
    simp only [goer]; omega

/-! ## What the promises for the loader ask -/

/-- What a caller hands over beside the file: the words, and what they held. -/
structure Room where
  /-- How many words. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat
  /-- What they held. -/
  earlier : Nat → UInt64

/-- Asks for words to relocate until there are no more, or `most` times. -/
def gather (ask : Nat → Next) : (most : Nat) → (call : Nat) → Option (List Nat)
  | 0, _ => none
  | most + 1, call => match ask call with
    | .word offset _ => (gather ask most (call + 1)).map (offset :: ·)
    | .finished => some []
    | .malformed => none

/-- Whether a part of this access holds the page. -/
def allows (parts : List Part) (access : Spec.Loader.Access) (page : Nat) : Bool :=
  parts.any fun p => p.access = access ∧ p.first ≤ page ∧ page < p.stop

/-- The plan that the firmware carries out, by the running code. No caller can hold 2^64
bytes, so there is no plan for them. -/
noncomputable def plan (r : Room) (file : Bytes) : Option LeanBoot.Loader.Plan :=
  if file.size < 2 ^ 64 then
    let s : Sizes := ⟨UInt64.ofNat file.size, r.words, r.enough⟩
    match opener.running s (file.byte, r.earlier) with
    | .ok p =>
      (gather (fun call => goer.running s ((file.byte, r.earlier), call)) (file.size / 2 + 1)
        0).map fun relocations =>
        { pages := p.pages
          copies := p.parts.map fun p => ⟨p.source, 4096 * p.first⟩
          relocations
          entry := p.entry
          writable := allows p.parts .data
          executable := allows p.parts .code }
    | .error _ => none
  else none

theorem gather_all {ask : Nat → Next} {P : Nat → Prop} (h : ∀ k o c, ask k = .word o c → P o) :
    ∀ {most call l}, gather ask most call = some l → ∀ o ∈ l, P o := by
  intro most
  induction most with
  | zero => intro _ _ e; cases e
  | succ most ih =>
    intro call l e o ho
    unfold gather at e
    split at e
    · next o' c hc =>
      cases e' : gather ask most (call + 1) with
      | none => rw [e'] at e; cases e
      | some l' =>
        rw [e'] at e
        cases e
        rcases List.mem_cons.mp ho with rfl | ho
        · exact h _ _ _ hc
        · exact ih e' o ho
    · cases e; cases ho
    · cases e

/-- A plan, in the terms of the specification. -/
theorem plan_from {r : Room} {file : Bytes} {q : LeanBoot.Loader.Plan} (e : plan r file = some q) :
    ∃ p : Program, Spec.Loader.Laid file.size p.pages p.parts ∧ p.entry % 4 = 0 ∧
      p.parts.any (·.runs p.entry) = true ∧ q.pages = p.pages ∧
      q.copies = p.parts.map (fun p => ⟨p.source, 4096 * p.first⟩) ∧ q.entry = p.entry ∧
      q.writable = allows p.parts .data ∧ q.executable = allows p.parts .code ∧
      ∀ o ∈ q.relocations, o + 8 ≤ 4096 * p.pages := by
  unfold plan at e
  split at e
  case isFalse => cases e
  next hs =>
    have en : (UInt64.ofNat file.size).toNat = file.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hs]
    dsimp only at e
    simp only [opener_kept.equal, goer_kept.equal] at e
    simp only [opener, goer, en] at e
    split at e
    case h_2 => cases e
    next p ep =>
      dsimp only at e
      obtain ⟨laid, four, runs⟩ := Spec.Loader.opened_ok ep
      cases eg : gather (fun call => steps (bytes file.size file.byte) p.pages call p.relocations)
          (file.size / 2 + 1) 0 with
      | none => rw [eg] at e; cases e
      | some l =>
        rw [eg] at e
        cases e
        exact ⟨p, laid, four, runs, rfl, rfl, rfl, rfl, rfl,
          gather_all (P := fun o => o + 8 ≤ 4096 * p.pages)
            (fun _ _ _ h => Spec.Loader.steps_word h) eg⟩

theorem allows_iff {ps : List Part} {access : Spec.Loader.Access} {page : Nat} :
    allows ps access page = true ↔
      ∃ p ∈ ps, p.access = access ∧ p.first ≤ page ∧ page < p.stop := by
  simp [allows, List.any_eq_true]

/-- Only one part holds a page. -/
theorem only {ps : List Part} (h : ps.Pairwise fun a b => a.stop ≤ b.first) {page : Nat} :
    ∀ {p q : Part}, p ∈ ps → q ∈ ps → p.first ≤ page → page < p.stop → q.first ≤ page →
      page < q.stop → p = q := by
  induction h with
  | nil => intro _ _ hp; cases hp
  | cons h _ ih =>
    intro p q hp hq a b c d
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · have := h q hq'; omega
    · have := h p hp'; omega
    · exact ih hp' hq' a b c d

theorem plan_kept (r : Room) : LeanBoot.Loader.Promise (plan r) where
  copies_inside file q e c hc := by
    obtain ⟨p, laid, -, -, e1, e2, -⟩ := plan_from e
    rw [e2] at hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1, -, h3, h4⟩ := laid.each a ha
    have := laid.fits
    rw [e1]
    refine ⟨h1, ?_⟩
    simp only [Part.stop] at h4 ⊢
    omega
  copies_apart file q e := by
    obtain ⟨p, laid, -, -, -, e2, -⟩ := plan_from e
    rw [e2, List.pairwise_map]
    refine laid.order.imp_of_mem fun {a b} ha hb h => Or.inl ?_
    have := (laid.each a ha).2.2.1
    simp only [Part.stop] at h ⊢
    omega
  relocations_inside file q e o ho := by
    obtain ⟨p, -, -, -, e1, -, -, -, -, h⟩ := plan_from e
    rw [e1]; exact h o ho
  never_both file q e page h := by
    obtain ⟨p, laid, -, -, -, -, -, e4, e5, -⟩ := plan_from e
    rw [e4, e5, allows_iff, allows_iff] at h
    obtain ⟨⟨a, ha, xa, a1, a2⟩, b, hb, xb, b1, b2⟩ := h
    have := only laid.order ha hb a1 a2 b1 b2
    subst this
    rw [xa] at xb
    cases xb
  entry_executable file q e := by
    obtain ⟨p, laid, four, runs, e1, -, e3, -, e5, -⟩ := plan_from e
    rw [e1, e3, e5, allows_iff]
    obtain ⟨a, ha, x⟩ := List.any_eq_true.mp runs
    simp only [Part.runs, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at x
    have := (laid.each a ha).2.2.2
    have := laid.fits
    exact ⟨four, by omega, a, ha, x⟩

/-- The plan does not depend on what the words held before. -/
theorem plan_same (r : Room) (earlier : Nat → UInt64) :
    plan { r with earlier } = plan r := by
  funext file
  unfold plan
  simp only [opener_kept.equal, goer_kept.equal]
  rfl

/-- The words that the firmware uses. By `plan_same` it does not matter what they hold. -/
def Room.firmware : Room := ⟨UInt64.ofNat (32 + 4 * Spec.Loader.rooms), by decide, fun _ => 0⟩

end LeanBoot.Core.Loader

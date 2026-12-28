-- SPDX-License-Identifier: MIT
import LeanBoot.DeviceTree.Refinement.Linked

/-!
# Device tree reader: an answer is safe to act on

Facts about the specification alone: the name of a node a finding comes from is a text
inside the tree, no range runs past the end of the address space, and a tree of more than
2 MiB is refused.
-/

namespace LeanBoot.Spec.DeviceTree

variable {t : Bytes} {h : Header} {room : Nat}

/-- A range holds a text and stands before its closing zero, after the header and before
the end of the tree. -/
structure Texted (t : Bytes) (total : Nat) (s : Span) : Prop where
  /-- It is not in the header. -/
  start : 40 ≤ s.start
  /-- It and its closing zero are in the tree. -/
  inside : s.start + s.length < total
  /-- A zero closes it. -/
  zero : t.byte (s.start + s.length) = 0
  /-- No zero stands before that one. -/
  none_before : ∀ p, s.Holds p → t.byte p ≠ 0

/-- What is true of every finding. -/
structure Safe (t : Bytes) (total : Nat) (f : Finding) : Prop where
  /-- Its name is that of a node, if it has one. -/
  name : f.name = ⟨0, 0⟩ ∨ Texted t total f.name
  /-- Its addresses exist. -/
  range : f.range.Inside (2 ^ 64)

/-- An answer whose findings are all safe. -/
def AllSafe (t : Bytes) (total : Nat) (answer : Answer) : Prop :=
  ∀ found, answer = .ok found → ∀ f ∈ found, Safe t total f

variable {total : Nat} {found : List Finding} {f : Finding}

theorem AllSafe.error (e : Refusal) : AllSafe t total (.error e) := fun _ x => by cases x

theorem AllSafe.ok (s : ∀ f ∈ found, Safe t total f) : AllSafe t total (.ok found) :=
  fun _ x => by cases x; exact s

theorem add_safe (s : ∀ f ∈ found, Safe t total f) (hf : Safe t total f) :
    AllSafe t total (add room found f) := by
  unfold add
  split
  · refine .ok fun g hg => ?_
    rcases List.mem_append.mp hg with hg | hg
    · exact s g hg
    · rw [List.mem_singleton.mp hg]; exact hf
  · exact .error _

theorem place_safe (s : ∀ f ∈ found, Safe t total f)
    (hf : f.name = ⟨0, 0⟩ ∨ Texted t total f.name) : AllSafe t total (place room found f) := by
  unfold place
  split
  · exact .ok s
  · split
    next c => exact add_safe s ⟨hf, c⟩
    next => exact .error _

theorem placeAll_safe {ranges : List Span} (s : ∀ f ∈ found, Safe t total f)
    (hf : f.name = ⟨0, 0⟩ ∨ Texted t total f.name) :
    AllSafe t total (placeAll room f ranges found) := by
  induction ranges generalizing f found with
  | nil => exact .ok s
  | cons range ranges ih =>
    unfold placeAll
    have p := place_safe (room := room) (f := { f with range := range }) s hf
    split
    next => exact .error _
    next found' e =>
      have s' := p found' e
      split
      · exact .ok s'
      next kind _ => exact ih (f := { f with kind := kind }) s' hf

theorem placed_safe {node : Node} {cells : Option (Nat × Nat)}
    (s : ∀ f ∈ found, Safe t total f) (hf : f.name = ⟨0, 0⟩ ∨ Texted t total f.name) :
    AllSafe t total (node.placed t h cells room f found) := by
  unfold Node.placed
  split
  · exact .error _
  · exact placeAll_safe s hf

theorem windows_safe {node : Node} {root : Option (Nat × Nat)}
    (s : ∀ f ∈ found, Safe t total f) (hn : Texted t total node.name) :
    AllSafe t total (node.windows t h root room found) := by
  unfold Node.windows
  repeat' split
  all_goals first
    | exact .ok s
    | exact .error _
    | exact placeAll_safe s (.inr hn)

theorem node_describeKept_safe {node : Node} {cells : Option (Nat × Nat)}
    (s : ∀ f ∈ found, Safe t total f) (hn : Texted t total node.name) :
    AllSafe t total (node.describeKept t h cells room found) := by
  unfold Node.describeKept
  repeat' split
  all_goals first
    | exact .ok s
    | exact .error _
    | exact placed_safe s (.inr hn)

theorem node_describe_safe {node : Node} {cells : Option (Nat × Nat)}
    (s : ∀ f ∈ found, Safe t total f) (hn : Texted t total node.name) :
    AllSafe t total (node.describe t h cells room found) := by
  have zero : (⟨0, 0⟩ : Span).Inside (2 ^ 64) := by decide
  unfold Node.describe
  repeat' split
  all_goals first
    | exact .ok s
    | exact .error _
    | exact windows_safe s hn
    | exact node_describeKept_safe s hn
    | exact add_safe s ⟨.inr hn, zero⟩
    | exact placed_safe s (.inr hn)

theorem node_reserve_safe {node : Node} {cells : Option (Nat × Nat)}
    (s : ∀ f ∈ found, Safe t total f) (hn : Texted t total node.name) :
    AllSafe t total (node.reserve t h cells room found) := by
  unfold Node.reserve
  repeat' split
  all_goals first
    | exact .ok s
    | exact .error _
    | exact placed_safe s (.inr hn)

theorem describe_safe {open_ : List Node} (s : ∀ f ∈ found, Safe t total f)
    (ho : ∀ n ∈ open_, Texted t total n.name) :
    AllSafe t total (describe t h room open_ found) := by
  unfold describe
  split
  · exact node_describe_safe s (ho _ (by simp))
  · split
    · exact node_reserve_safe s (ho _ (by simp))
    · exact .ok s
  · exact .ok s

theorem opens_texted {stop p q : Nat} {name : Span} (hp : 40 ≤ p) (hs : stop ≤ total)
    (e : token? t stop p = some (.opens name, q)) : Texted t total name := by
  unfold token? at e
  split at e
  · cases e
  split at e
  next =>
    unfold firstZero at e
    simp only [Option.map_map, Option.map_eq_some_iff, List.find?_eq_some_iff_append] at e
    obtain ⟨i, ⟨h0, before, after, el, hb⟩, e⟩ := e
    simp only [Function.comp, Prod.mk.injEq, Token.opens.injEq] at e
    obtain ⟨rfl, -⟩ := e
    have hl := congrArg List.length el
    simp only [List.length_range, List.length_append, List.length_cons] at hl
    have hi : i = before.length := by
      have := congrArg (·[before.length]?) el
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero] at this
      rw [List.getElem?_range (by omega)] at this
      exact (Option.some.inj this).symm
    have eq : p + 4 + (p + 4 + i - (p + 4)) = p + 4 + i := by omega
    refine ⟨by simp only; omega, by simp only; omega, ?_, ?_⟩
    · simp only [eq]; simpa using h0
    · rintro x ⟨h1, h2⟩
      simp only at h1 h2
      have hm : x - (p + 4) ∈ before := by
        have hlt : x - (p + 4) < before.length := by omega
        have := congrArg (·[x - (p + 4)]?) el
        simp only [List.getElem?_append_left hlt] at this
        rw [List.getElem?_range (by omega)] at this
        exact List.mem_of_getElem? this.symm
      have := hb _ hm
      rw [show p + 4 + (x - (p + 4)) = x by omega] at this
      simpa using this
  repeat' split at e
  all_goals simp at e

theorem token_after {stop p q : Nat} {token : Token} (e : token? t stop p = some (token, q)) :
    p ≤ q := by
  unfold token? at e
  repeat' split at e
  all_goals simp only [Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e
  next =>
    unfold firstZero at e
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨_, ⟨i, -, rfl⟩, -, rfl⟩ := e
    unfold align; omega
  all_goals (obtain ⟨-, rfl⟩ := e; first | omega | (unfold align; omega))

theorem walk_safe (hi : h.structure_.start + h.structure_.length ≤ h.total) {fuel p : Nat}
    {open_ : List Node} {reading : Bool} (hp : 40 ≤ p) (s : ∀ f ∈ found, Safe t h.total f)
    (ho : ∀ n ∈ open_, Texted t h.total n.name) :
    AllSafe t h.total (walk t h room fuel p open_ reading found) := by
  induction fuel generalizing p open_ reading found with
  | zero => exact .error _
  | succ fuel ih =>
    have made : AllSafe t h.total (if reading then describe t h room open_ found else .ok found) := by
      split
      · exact describe_safe s ho
      · exact .ok s
    unfold walk
    split
    next => exact .error _
    next p' e => exact ih (Nat.le_trans hp (token_after e)) s ho
    next name value p' e =>
      split
      next n rest =>
        refine ih (Nat.le_trans hp (token_after e)) s fun k hk => ?_
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ho n (by simp)
        · exact ho k (by simp [hk])
      next => exact .error _
    next name p' e =>
      split
      next => exact .error _
      next found' e' =>
        refine ih (Nat.le_trans hp (token_after e)) (made _ e') fun k hk => ?_
        rcases List.mem_cons.mp hk with rfl | hk
        · exact opens_texted hp hi e
        · exact ho k hk
    next p' e =>
      split
      next => exact .error _
      next a rest =>
        split
        next => exact .error _
        next found' e' =>
          split
          · exact .ok (made _ e')
          · exact ih (Nat.le_trans hp (token_after e)) (made _ e') fun k hk => ho k (by simp [hk])

theorem reservations_safe {fuel p : Nat} (s : ∀ f ∈ found, Safe t h.total f) :
    AllSafe t h.total (reservations t total room fuel p found) := by
  induction fuel generalizing p found with
  | zero => exact .error _
  | succ fuel ih =>
    unfold reservations
    split
    · exact .error _
    split
    · exact .ok s
    split
    next found' e => exact ih (place_safe s (.inl rfl) _ e)
    next => exact .error _

/-- What a header that is accepted says. -/
theorem header_facts (e : header? t = some h) :
    40 ≤ t.size ∧ h.total = LeanBoot.DeviceTree.statedSize t ∧ h.total ≤ t.size ∧
      h.total ≤ 2 ^ 21 ∧ 40 ≤ h.structure_.start ∧ h.structure_.Inside h.total ∧
      h.strings.Inside h.total := by
  unfold header? size? at e
  split at e
  · cases e
  split at e
  · cases e
  next total hs =>
    split at hs
    next c =>
      cases hs
      simp only at e
      split at e
      next c' => cases e; exact ⟨by omega, rfl, c'.1, c.2.2, c'.2.2.2.2.2.1, c'.2.2.2.2.2.2⟩
      next => cases e
    next => cases hs

/-- Every finding of an answer is safe, and the tree is all there and no larger than Linux
allows. -/
theorem read_safe (e : read t room = .ok found) :
    40 ≤ t.size ∧ LeanBoot.DeviceTree.statedSize t ≤ t.size ∧
      LeanBoot.DeviceTree.statedSize t ≤ 2 ^ 21 ∧
      ∀ f ∈ found, Safe t (LeanBoot.DeviceTree.statedSize t) f := by
  unfold read at e
  split at e
  next => cases e
  next h eh =>
    obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := header_facts eh
    rw [← h1]
    refine ⟨h0, h2, h3, ?_⟩
    split at e
    next => cases e
    next first er =>
      exact walk_safe h5 h4 (reservations_safe (by simp) _ er) (by simp) _ e

end LeanBoot.Spec.DeviceTree

section

/-!
# Device tree reader: the promises are kept
-/

-- A chain of stores is simplified by one list of rules, not all of use in each place.
set_option linter.unusedSimpArgs false

namespace LeanBoot.Core.DeviceTree

open LeanBoot.Spec.DeviceTree
open Mem (word put)

variable {n w : UInt64} {t : Input n} {m : Mem w}

/-! ## What the promises for device trees ask -/

/-- What a caller asks with: the words it hands over, and what they held. -/
structure Question where
  /-- How many words. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat
  /-- What they held. -/
  earlier : Nat → UInt64

/-- What the firmware takes from the findings: the names of nodes, and ranges of
addresses. A finding of the reservation block has no name. No property's value leaves the
reader as a range of the tree: it is decoded inside. -/
def found (findings : List Finding) : LeanBoot.DeviceTree.Found where
  strings := (findings.map (·.name)).filter (· ≠ ⟨0, 0⟩)
  values := []
  addresses := findings.map (·.range)

/-- The running reader on a tree. No caller can hold 2^64 bytes, so there is no answer
for them. -/
noncomputable def find (q : Question) (tree : Bytes) : Option LeanBoot.DeviceTree.Found :=
  if tree.size < 2 ^ 64 then
    match reader.running ⟨UInt64.ofNat tree.size, q.words, q.enough⟩ (tree.byte, q.earlier) with
    | .ok findings => some (found findings)
    | .error _ => none
  else none

/-- What the reader found, in the terms of its specification. -/
theorem find_safe {q : Question} {tree : Bytes} {f : LeanBoot.DeviceTree.Found}
    (e : find q tree = some f) : ∃ findings, f = found findings ∧
      LeanBoot.DeviceTree.statedSize tree ≤ tree.size ∧
      LeanBoot.DeviceTree.statedSize tree ≤ 2 ^ 21 ∧
      ∀ g ∈ findings, Safe tree (LeanBoot.DeviceTree.statedSize tree) g := by
  unfold find at e
  split at e
  case isFalse => cases e
  next hs =>
    rw [reader_kept.equal] at e
    split at e
    case h_2 => cases e
    next findings er =>
      cases e
      have en : (UInt64.ofNat tree.size).toNat = tree.size := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hs]
      simp only [reader, en] at er
      obtain ⟨h0, h1, h2, h3⟩ := read_safe er
      have es : LeanBoot.DeviceTree.statedSize (bytes tree.size tree.byte) =
          LeanBoot.DeviceTree.statedSize tree := by
        have h0 : 40 ≤ tree.size := h0
        simp only [LeanBoot.DeviceTree.statedSize, Bytes.big, bytes]
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      rw [es] at h1 h2 h3
      refine ⟨findings, rfl, h1, h2, fun g hg => ?_⟩
      have h1 : LeanBoot.DeviceTree.statedSize tree ≤ tree.size := h1
      obtain ⟨hn, hr⟩ := h3 g hg
      refine ⟨hn.imp id fun x => ⟨x.start, x.inside, ?_, fun p hp => ?_⟩, hr⟩
      · have := x.zero
        have := x.inside
        simp only [bytes] at *
        rw [ite_eq_left (by omega)] at *; assumption
      · have h := x.none_before p hp
        have := x.inside
        have := hp.2
        simp only [bytes] at h
        rwa [ite_eq_left (by omega)] at h

theorem find_kept : LeanBoot.DeviceTree.Promise find where
  strings_inside q tree f e s hs := by
    obtain ⟨findings, rfl, h1, -, h⟩ := find_safe e
    simp only [found, List.mem_filter, List.mem_map, decide_eq_true_eq] at hs
    obtain ⟨⟨g, hg, rfl⟩, ne⟩ := hs
    have x := (h g hg).name.resolve_left ne
    exact ⟨x.inside, h1, x.zero, x.none_before⟩
  values_inside q tree f e v hv := by
    obtain ⟨findings, rfl, -⟩ := find_safe e
    cases hv
  addresses_do_not_wrap q tree f e a ha := by
    obtain ⟨findings, rfl, -, -, h⟩ := find_safe e
    simp only [found, List.mem_map] at ha
    obtain ⟨g, hg, rfl⟩ := ha
    exact (h g hg).range
  large_refused q tree hl := by
    cases e : find q tree with
    | none => rfl
    | some f => obtain ⟨-, -, -, h, -⟩ := find_safe e; omega

end LeanBoot.Core.DeviceTree

end

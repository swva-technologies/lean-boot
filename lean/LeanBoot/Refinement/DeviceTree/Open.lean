-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.DeviceTree.Describe

/-!
# Device tree reader: the open nodes

What the core remembers of the nodes that are open, and the steps that change it: a
node opens, one of its properties is read, and its properties end.
-/

-- A chain of stores is simplified by one list of rules, not all of use in each place.
set_option linter.unusedSimpArgs false

namespace LeanBoot.Core.DeviceTree

open LeanBoot.Spec.DeviceTree
open Mem (word put)

variable {n w : UInt64} {t : Input n} {h : Header} {m : Mem w} {node : Node}

/-- A node is `/reserved-memory`, by its name. -/
noncomputable abbrev isReserved (t : Input n) (a : Node) : Bool :=
  is t.view ⟨a.name.start, a.name.length + 1⟩ "reserved-memory"

/-- What the core keeps of open nodes whose properties are over: the cells of the root,
and of its child whether it is `/reserved-memory`, and its cells. -/
def Settled (t : Input n) (h : Header) (m : Mem w) : List Node → Prop
  | [] => True
  | [r] => Cells (m.read 6) (r.cells? t.view h)
  | [a, r] => Cells (m.read 6) (r.cells? t.view h) ∧ Cells (m.read 7) (a.cells? t.view h) ∧
      m.read 8 = if isReserved t a then 1 else 0
  | _ :: a :: b :: rest => Settled t h m (a :: b :: rest)

theorem Settled.keeps {l : List Nat} {m' : Mem w} (hk : Keeps l m m')
    (hl : 6 ∉ l ∧ 7 ∉ l ∧ 8 ∉ l) : ∀ {o : List Node}, Settled t h m o → Settled t h m' o
  | [], _ => trivial
  | [_], s => by unfold Settled at *; rw [hk 6 (by decide) hl.1]; exact s
  | [_, _], s => by
    unfold Settled at *
    rw [hk 6 (by decide) hl.1, hk 7 (by decide) hl.2.1, hk 8 (by decide) hl.2.2]; exact s
  | _ :: _ :: _ :: _, s => by unfold Settled at *; exact Settled.keeps hk hl s

theorem Settled.tail {a : Node} : ∀ {o : List Node}, Settled t h m (a :: o) → Settled t h m o
  | [], _ => trivial
  | [_], s => s.1
  | _ :: _ :: _, s => s

/-! ## Properties -/

theorem value_append (node : Node) (q : Nat × Span) (text : String) :
    ({ node with properties := node.properties ++ [q] } : Node).value? t.view h text =
      (node.value? t.view h text).or
        (if named t.view h q.1 text then some q.2 else none) := by
  unfold Node.value?
  simp only [List.find?_append]
  cases node.properties.find? _ with
  | some x => rfl
  | none =>
    simp only [Option.none_or, Option.map_none]
    cases c : named t.view h q.1 text <;> simp [List.find?, c]

theorem pack_eq (a b : UInt64) (v : Span) (ha : a.toNat = v.start) (hb : b.toNat = v.length)
    (h0 : 0 < v.start) (h1 : v.start + v.length ≤ n.toNat)
    (h2 : v.start + v.length ≤ 2097152) : Packs n (a * 4294967296 + b) (some v) := by
  refine ⟨?_, h0, h1, h2⟩
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem note_known {most : Nat} (hf : Fits n h) (k : Known t h m node most)
    (hd : (m.read 2).toNat ≤ 3) {strings size name start length : UInt64} {v : Span}
    (hs : strings.toNat = h.strings.start) (hz : size.toNat = h.strings.length)
    (hn : name.toNat < 4294967296)
    (ha : start.toNat = v.start) (hb : length.toNat = v.length)
    (h0 : 0 < v.start) (h1 : v.start + v.length ≤ h.total) {most' : Nat} (hm : most ≤ most')
    (hv : v.length ≤ most') :
    Known t h (note t strings size name start length m)
      { node with properties := node.properties ++ [(name.toNat, v)] } most' := by
  have hst := hf.strings
  have hsm := hf.small
  have htot := hf.total
  have short : ∀ text v', ({ node with properties := node.properties ++ [(name.toNat, v)] } :
      Node).value? t.view h text = some v' → v'.length ≤ most' := by
    intro text v' e
    rw [value_append] at e
    cases c : node.value? t.view h text with
    | some x =>
      rw [c] at e; cases e
      exact Nat.le_trans (k.short _ _ c) hm
    | none =>
      rw [c, Option.none_or] at e
      split at e
      · cases e; exact hv
      · cases e
  -- Nothing is noted: the property is not a known one, or its name is outside.
  have same : (∀ j, ∀ hj : j < 14, named t.view h name.toNat (names[j]'hj) = false) →
      Known t h m { node with properties := node.properties ++ [(name.toNat, v)] } most' := by
    intro no
    refine ⟨fun j hj => ?_, k.start, k.length, k.small, short⟩
    rw [value_append]
    simp only [no j hj, Bool.false_eq_true, ite_false, Option.or_none]
    exact k.slots j hj
  unfold note
  have le3 : m.word 2 ≤ 3 := by rw [UInt64.le_iff_toNat_le, Mem.word_eq]; exact hd
  simp only [le3, true_and]
  by_cases c : name ≤ size
  case neg =>
    rw [ite_eq_right c]
    refine same fun j hj => ?_
    have : ¬ name.toNat ≤ h.strings.length := by
      rwa [UInt64.le_iff_toNat_le, hz] at c
    simp [named, this]
  rw [ite_eq_left c]
  rw [UInt64.le_iff_toNat_le, hz] at c
  have ep : (strings + name).toNat = h.strings.start + name.toNat := by
    rw [UInt64.toNat_add, hs]; omega
  have el : (size - name).toNat = h.strings.length - name.toNat := by
    rw [UInt64.toNat_sub, hz]; omega
  have ke := known_eq t (strings + name) (size - name) (by omega)
  generalize known t (strings + name) (size - name) = x at ke
  have ke' : ∀ j, ∀ hj : j < 14, named t.view h name.toNat (names[j]'hj) = decide (x.toNat = j) := by
    intro j hj
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ke j hj, named, span, ep, el]
    simp [c]
  unfold keep
  by_cases c2 : x < 14
  case neg =>
    rw [dite_eq_right c2]
    refine same fun j hj => ?_
    have : ¬ x.toNat < 14 := fun e => c2 (UInt64.lt_iff_toNat_lt.mpr e)
    rw [ke' j hj, decide_eq_false_iff_not]; omega
  rw [dite_eq_left c2]
  have x14 : x.toNat < 14 := UInt64.lt_iff_toNat_lt.mp c2
  have ex : (16 + x).toNat = 16 + x.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have old := k.slots.get x x14 (by omega)
  generalize ev : node.value? t.view h (names[x.toNat]'x14) = o at old
  match o with
  | some o =>
    dsimp only
    rw [ite_eq_right old.ne_zero]
    refine ⟨fun j hj => ?_, k.start, k.length, k.small, short⟩
    rw [value_append]
    simp only [ke' j hj, decide_eq_true_eq]
    by_cases e : x.toNat = j
    · subst e; rw [ev, Option.some_or, ← ev]; exact k.slots x.toNat hj
    · rw [ite_eq_right e, Option.or_none]; exact k.slots j hj
  | none =>
    have old : value m x _ = 0 := old
    dsimp only
    rw [ite_eq_left old]
    refine ⟨fun j hj => ?_, ?_, ?_, k.small, short⟩
    · rw [value_append, Mem.read_put, ex]
      simp only [ke' j hj, decide_eq_true_eq]
      by_cases e : x.toNat = j
      · subst e
        rw [ite_eq_left rfl, ite_eq_left rfl, ev, Option.none_or]
        exact pack_eq _ _ _ ha hb h0 (by omega) (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right e, Option.or_none]; exact k.slots j hj
    · rw [Mem.read_put, ite_eq_right (by omega)]; exact k.start
    · rw [Mem.read_put, ite_eq_right (by omega)]; exact k.length

theorem note_quiet (strings size name start length : UInt64) :
    Quiet [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] m
      (note t strings size name start length m) 0 := by
  unfold note
  split
  case isFalse => exact Quiet.refl _ m
  generalize known t (strings + name) (size - name) = x
  unfold keep
  split
  case isFalse => exact Quiet.refl _ m
  next c =>
    have x14 : x.toNat < 14 := UInt64.lt_iff_toNat_lt.mp c
    have ex : (16 + x).toNat = 16 + x.toNat := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    dsimp only
    split
    · refine (Quiet.refl _ m).put _ _ _ ?_ (by omega)
      rw [ex]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · exact Quiet.refl _ m

/-! ## The end of the properties -/

theorem settle_did {o : List Node} {reading : Bool} {most : Nat} {found : List Finding}
    (hh : Holds m found) (h0 : m.read 0 = 1) (hd : (m.read 2).toNat = o.length)
    (hr : m.read 3 = if reading then 1 else 0)
    (hs : Settled t h m (if reading then o.tail else o))
    (hk : reading = true → ∀ a rest, o = a :: rest → o.length ≤ 3 → Known t h m a most) :
    Did [0, 1, 6, 7, 8, 9, 10, 11, 12, 13] m (settle t m)
      (if reading then Spec.DeviceTree.describe t.view h (roomIn w) o found else .ok found)
      (2 * most + 1) ∧ Settled t h (settle t m) o := by
  unfold settle
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hr]
  cases reading with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ite_true] at hs ⊢
    exact ⟨nothing_did hh _ _ (by simp),
      hs.keeps ((Keeps.refl [0] m).put 0 0 (by decide) (by simp)) (by simp)⟩
  | true =>
    simp only [ite_true] at hs ⊢
    rw [ite_eq_right (by decide)]
    have dep : ∀ k : UInt64, (m.read 2 = k) = (o.length = k.toNat) := by
      intro k; rw [← UInt64.toNat_inj, hd]
    simp only [dep, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    match o, hk rfl with
    | [], _ =>
      exact ⟨nothing_did hh _ _ (by simp), trivial⟩
    | [r], hk =>
      have k := hk r [] rfl (by simp)
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, ite_true]
      refine ⟨⟨⟨by simp, (hh.put _ _ _ (by simp)).put _ _ _ (by simp)⟩,
        ((Keeps.refl _ m).put _ _ _ (by simp)).put _ _ _ (by simp), by simp⟩, ?_⟩
      show Cells _ _
      simpa using cells_eq k.slots
    | [a, r], hk =>
      have k := hk a [r] rfl (by simp)
      have hs : Cells (m.read 6) (r.cells? t.view h) := hs
      have same : (is% t (m.read 4) (m.read 5 + 1) "reserved-memory") = isReserved t a := by
        have e5 : (m.read 5 + 1).toNat = a.name.length + 1 := by
          have := k.small
          simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, k.length]
          omega
        rw [is_reserved_memory _ _ _ (by have := k.small; rw [k.start]; omega), span, k.start, e5]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceEqDiff, ite_false,
        ite_true, same]
      have q : Quiet [7, 8] m ((m.put 7 (cells t m)).put 8 (if isReserved t a then 1 else 0)) 0 :=
        ((Quiet.refl _ m).put _ _ _ (by simp) (by simp)).put _ _ _ (by simp) (by simp)
      have e8 : ((m.put 7 (cells t m)).put 8 (if isReserved t a then 1 else 0)).read 8 =
          if isReserved t a then 1 else 0 := by simp
      have e7 : ((m.put 7 (cells t m)).put 8 (if isReserved t a then 1 else 0)).read 7 =
          cells t m := by simp
      generalize (m.put 7 (cells t m)).put 8 (if isReserved t a then 1 else 0) = m1 at *
      have k1 : Known t h m1 a most := by
        refine ⟨fun j hj => ?_, ?_, ?_, k.small, k.short⟩
        · rw [q.keeps _ (by omega) (by simp; omega)]; exact k.slots j hj
        · rw [q.keeps 4 (by omega) (by simp)]; exact k.start
        · rw [q.keeps 5 (by omega) (by simp)]; exact k.length
      have h6 : Cells (m1.read 6) (r.cells? t.view h) := by
        rw [q.keeps 6 (by omega) (by simp)]; exact hs
      have d := describe_did k1 (q.holds _ hh) (by rw [q.keeps 0 (by omega) (by simp)]; exact h0) h6
        (by rw [e7]; exact cells_eq k.slots)
      refine ⟨((q.mono (l' := [0, 1, 6, 7, 8, 9, 10, 11, 12, 13]) (by simp) (Nat.le_refl _)).then
        (d.mono (by simp) (Nat.le_refl _))).mono (List.Subset.refl _) (by omega), ?_⟩
      refine Settled.keeps (m := m1) d.keeps (by simp) ?_
      exact ⟨h6, by rw [e7]; exact cells_eq k.slots, e8⟩
    | [a, b, r], hk =>
      have k := hk a [b, r] rfl (by simp)
      have hs : Settled t h m [b, r] := hs
      obtain ⟨_, h7, h8⟩ := id hs
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceEqDiff, ite_false,
        true_and]
      have one : (m.read 8 = 1) = (isReserved t b = true) := by
        rw [h8]; cases isReserved t b <;> simp
      simp only [one]
      have out : ∀ {m' ans}, Did [0, 1, 9, 10, 11, 12, 13] m m' ans (2 * most + 1) →
          Did [0, 1, 6, 7, 8, 9, 10, 11, 12, 13] m m' ans (2 * most + 1) ∧
            Settled t h m' [a, b, r] := fun d =>
        ⟨d.mono (by simp) (Nat.le_refl _), hs.keeps d.keeps (by simp)⟩
      unfold Spec.DeviceTree.describe
      by_cases c : isReserved t b = true
      · dsimp only
        rw [ite_eq_left c, ite_eq_left c]
        exact out (reserve_did k hh h0 h7)
      · dsimp only
        rw [ite_eq_right c, ite_eq_right c]
        exact out (nothing_did hh _ _ (by simp))
    | a :: b :: c :: d :: rest, hk =>
      have ne : ∀ k ≤ 3, ((a :: b :: c :: d :: rest).length = k) = False := by
        intro k hk; simp; omega
      have hs : Settled t h m (b :: c :: d :: rest) := hs
      simp only [ne 1 (by omega), ne 2 (by omega), ne 3 (by omega), ite_false, false_and]
      exact ⟨nothing_did hh _ _ (by simp),
        Settled.keeps (o := a :: b :: c :: d :: rest)
          ((Keeps.refl [0] m).put 0 0 (by decide) (by simp)) (by simp) hs⟩

/-! ## Opening a node -/

/-- The words that opening a node changes. -/
abbrev pushed : List Nat := [0, 2, 3, 4, 5, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]

/-- What opening a node leaves. -/
structure Pushed (t : Input n) (h : Header) (m m' : Mem w) (depth : Nat) (name : Span)
    (most : Nat) : Prop where
  /-- Little changed. -/
  quiet : Quiet pushed m m' 0
  /-- Work is under way. -/
  status : m'.read 0 = 1
  /-- One more node is open. -/
  deeper : (m'.read 2).toNat = depth + 1
  /-- Its properties are not over. -/
  reading : m'.read 3 = 1
  /-- It has none yet. -/
  known : depth < 3 → Known t h m' { name := name } most

theorem push_did (name length : UInt64) {depth : Nat} (hd : (m.read 2).toNat = depth)
    (hl : depth < 4294967296) (hn : name.toNat + length.toNat < 4294967296) (most : Nat) :
    Pushed t h m (push m name length) depth ⟨name.toNat, length.toNat⟩ most := by
  have q : Quiet pushed m
      (put (put (put (put (put m 0 1) 2 (m.word 2 + 1)) 3 1) 4 name) 5 length) 0 :=
    (((((Quiet.refl _ m).put _ _ _ (by simp) (by simp)).put _ _ _ (by simp) (by simp)).put _ _ _
      (by simp) (by simp)).put _ _ _ (by simp) (by simp)).put _ _ _ (by simp) (by simp)
  have e2 : (m.read 2 + 1).toNat = depth + 1 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hd]; omega
  have lt : (m.word 2 < 3) ↔ depth < 3 := by
    rw [UInt64.lt_iff_toNat_lt, Mem.word_eq, ← hd]; rfl
  unfold push
  by_cases c : depth < 3
  · simp only [lt, ite_eq_left c]
    refine ⟨?_, by simp, by simpa using e2, by simp, fun _ => ?_⟩
    · iterate 14 refine Quiet.put ?_ _ _ _ (by simp) (by simp)
      exact q
    · refine ⟨fun j hj => ?_, by simp, by simp, hn, fun _ _ e => by cases e⟩
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
        j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
      show _ = _
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
  · simp only [lt, ite_eq_right c]
    exact ⟨q, by simp, by simpa using e2, by simp, fun x => absurd x c⟩

/-! ## The end of a name -/

/-- What a search for a zero byte between two places leaves. -/
def Searched (t : Input n) (m : Mem w) (p stop : UInt64) (m' : Mem w) : Option Nat → Prop
  | none => Quiet [13] m m' (stop.toNat - p.toNat) ∧ m'.read 13 = stop
  | some z => Quiet [13] m m' (z - p.toNat + 1) ∧ (m'.read 13).toNat = z ∧ p.toNat ≤ z ∧
      z < stop.toNat ∧ t.view.byte z = 0 ∧ ∀ i, p.toNat ≤ i → i < z → t.view.byte i ≠ 0

theorem firstZero_eq (p stop : UInt64) (hp : p.toNat ≤ stop.toNat) (hs : stop.toNat < 2 ^ 63) :
    Searched t m p stop (firstZero t p stop m)
      (Spec.DeviceTree.firstZero t.view p.toNat stop.toNat) := by
  unfold firstZero
  generalize hans : Spec.DeviceTree.firstZero t.view p.toNat stop.toNat = ans
  have none_ : (∀ i, p.toNat ≤ i → i < stop.toNat → t.view.byte i ≠ 0) → ans = none := by
    intro no
    rw [← hans, Spec.DeviceTree.firstZero, Option.map_eq_none_iff, List.find?_eq_none]
    intro i hi
    have := List.mem_range.mp hi
    simpa using no (p.toNat + i) (by omega) (by omega)
  have some_ : ∀ z, p.toNat ≤ z → z < stop.toNat → t.view.byte z = 0 →
      (∀ i, p.toNat ≤ i → i < z → t.view.byte i ≠ 0) → ans = some z := by
    intro z h1 h2 h3 h4
    rw [← hans, Spec.DeviceTree.firstZero, Option.map_eq_some_iff]
    refine ⟨z - p.toNat, ?_, by omega⟩
    rw [List.find?_range_eq_some]
    refine ⟨by simp [Nat.add_sub_cancel' h1, h3], by simp; omega, fun j hj => ?_⟩
    simpa using h4 (p.toNat + j) (by omega) (by omega)
  clear hans
  refine loop_rule
    (P := fun left x m' => x.toNat + left = stop.toNat ∧ p.toNat ≤ x.toNat ∧
      (∀ i, p.toNat ≤ i → i < x.toNat → t.view.byte i ≠ 0) ∧
      Quiet [13] m m' (x.toNat - p.toNat) ∧ m'.read 13 = stop)
    (Q := fun m' => Searched t m p stop m' ans) ?_ ?_ ?_
  · rintro left x m' ⟨h1, h2, h3, q, h4⟩
    simp only [at_zero]
    by_cases c : t.view.byte x.toNat = 0
    · simp only [c, ite_true]
      rw [some_ x.toNat h2 (by omega) c h3]
      exact ⟨q.tick.put _ _ _ (by simp) (by simp), by simp, h2, by omega, c, h3⟩
    · simp only [c, ite_false]
      have e : (x + 1).toNat = x.toNat + 1 := by
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
      refine ⟨by omega, by omega, fun i hi hj => ?_, ?_, h4⟩
      · rcases Nat.lt_or_ge i x.toNat with c2 | c2
        · exact h3 i hi c2
        · obtain rfl : i = x.toNat := by omega
          exact c
      · exact q.tick.mono (List.Subset.refl _) (by omega)
  · rintro x m' ⟨h1, h2, h3, q, h4⟩
    have e : x.toNat = stop.toNat := by omega
    rw [none_ fun i hi hj => h3 i hi (by omega)]
    exact ⟨by rw [← e]; exact q, h4⟩
  · refine ⟨by rw [UInt64.toNat_sub]; omega, Nat.le_refl _, fun i hi hj => by omega, ?_, by simp⟩
    exact ((Quiet.refl _ m).put _ _ _ (by simp) (by simp)).mono (List.Subset.refl _) (by omega)

end LeanBoot.Core.DeviceTree

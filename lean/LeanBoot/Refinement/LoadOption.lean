-- SPDX-License-Identifier: MIT
import LeanBoot.Core.LoadOption
import LeanBoot.Refinement.Calls
import LeanBoot.Refinement.Text
import LeanBoot.Spec.LoadOption

/-!
# Load options: the core keeps its promises

`reader` is the linked call beside its specification, and `find` is what the firmware makes of its
answer.
-/

namespace LeanBoot.Core.LoadOption

open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Spec.LoadOption (Answer ending pathLength)
open Mem (word put)

variable {n w : UInt64} {m : Mem w}

theorem plus {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem four_eq : (4 : UInt64).toNat = 4 := rfl
theorem two_eq : (2 : UInt64).toNat = 2 := rfl

/-! ## The two loops

`f` stands for a function here, or Lean's kernel would work out its sums. -/

/-- What the search for a 0 leaves. -/
theorem describe_loop {f : UInt64 → UInt64} {g : Nat → Nat} {most : UInt64} (lt : 6 + 2 * most.toNat < 2 ^ 64)
    (hf : ∀ k : UInt64, k.toNat < most.toNat → (f k = 0 ↔ g k.toNat = 0)) :
    let m' := loop most 0 (put m 5 0) fun k m =>
      if f k = 0 then .stop (put m 5 (8 + 2 * k)) else .again (k + 1) m
    m'.rounds ≤ m.rounds + most.toNat ∧ (∀ j, j ≠ 5 → m'.read j = m.read j) ∧
      match (List.range most.toNat).find? fun k => decide (g k = 0) with
      | none => m'.read 5 = 0
      | some k => k < most.toNat ∧ (m'.read 5).toNat = 8 + 2 * k := by
  dsimp only
  refine loop_rule (P := fun left x m' => x.toNat + left = most.toNat ∧
      (∀ j, j ≠ 5 → m'.read j = m.read j) ∧ m'.read 5 = 0 ∧
      m'.rounds + left = m.rounds + most.toNat ∧ ∀ j < x.toNat, g j ≠ 0)
    (Q := fun m' => m'.rounds ≤ m.rounds + most.toNat ∧ (∀ j, j ≠ 5 → m'.read j = m.read j) ∧
      match (List.range most.toNat).find? fun k => decide (g k = 0) with
      | none => m'.read 5 = 0
      | some k => k < most.toNat ∧ (m'.read 5).toNat = 8 + 2 * k) ?_ ?_ ?_
  · rintro left x m' ⟨hx, k, z, rs, no⟩
    have hf := hf x (by omega)
    by_cases c : f x = 0
    · rw [ite_eq_left c]
      have found : (List.range most.toNat).find? (fun k => decide (g k = 0)) = some x.toNat := by
        rw [List.find?_range_eq_some]
        exact ⟨by simpa using hf.mp c, List.mem_range.mpr (by omega), fun j hj => by simpa using no j hj⟩
      rw [found]
      refine ⟨by rw [Mem.rounds_put, Mem.rounds_tick]; omega, fun j hj => ?_, by omega, ?_⟩
      · rw [Mem.read_put]; exact (ite_eq_right hj).trans (k j hj)
      · rw [Mem.read_put]
        refine (congrArg UInt64.toNat (ite_eq_left rfl)).trans ?_
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        omega
    · rw [ite_eq_right c]
      refine ⟨by rw [plus (by rw [UInt64.toNat_one]; omega), UInt64.toNat_one]; omega, k, z,
        by rw [Mem.rounds_tick]; omega, fun j hj => ?_⟩
      rw [plus (by rw [UInt64.toNat_one]; omega), UInt64.toNat_one] at hj
      by_cases e : j = x.toNat
      · rw [e]; exact mt hf.mpr c
      · exact no j (by omega)
  · rintro x m' ⟨hx, k, z, rs, no⟩
    have found : (List.range most.toNat).find? (fun k => decide (g k = 0)) = none := by
      rw [List.find?_eq_none]
      intro j hj
      simpa using no j (by have := List.mem_range.mp hj; omega)
    rw [found]
    exact ⟨by omega, k, z⟩
  · refine ⟨Nat.zero_add _, fun j hj => ?_, ?_, by rw [Mem.rounds_put], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · rw [Mem.read_put]; exact ite_eq_right hj
    · rw [Mem.read_put]; exact ite_eq_left rfl

theorem describe_did (t : Input n) : (describe t m).rounds ≤ m.rounds + n.toNat / 2 ∧
    (∀ j, j ≠ 5 → (describe t m).read j = m.read j) ∧
    match ending t.view with
    | none => (describe t m).read 5 = 0
    | some k => 8 + 2 * k ≤ n.toNat ∧ ((describe t m).read 5).toNat = 8 + 2 * k := by
  have hn := n.toNat_lt
  have six : (6 : UInt64).toNat = 6 := rfl
  have most : (if n < 6 then 0 else (n - 6) / 2).toNat = (n.toNat - 6) / 2 := by
    have t : n < 6 ↔ n.toNat < 6 := by rw [UInt64.lt_iff_toNat_lt, six]
    by_cases c : n.toNat < 6
    · rw [ite_eq_left (t.mpr c)]; simp; omega
    · rw [ite_eq_right (mt t.mp c)]
      simp only [UInt64.toNat_div, UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
  have := describe_loop (m := m) (f := fun k => t.half (6 + 2 * k))
    (g := fun k => t.view.little (6 + 2 * k) 2) (most := if n < 6 then 0 else (n - 6) / 2)
    (by omega) (fun k hk => by
      have e : (6 + 2 * k).toNat = 6 + 2 * k.toNat := by
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        omega
      rw [← UInt64.toNat_inj, half_eq t _ (by omega), e]; rfl)
  dsimp only at this
  rw [most] at this
  unfold ending
  rw [show t.view.size = n.toNat from rfl]
  unfold describe
  generalize (loop (if n < 6 then 0 else (n - 6) / 2) 0 (put m 5 0) fun k m =>
    if t.half (6 + 2 * k) = 0 then .stop (put m 5 (8 + 2 * k)) else .again (k + 1) m) = m' at *
  obtain ⟨h1, h2, h3⟩ := this
  refine ⟨by omega, h2, ?_⟩
  split at h3
  · exact h3
  · exact ⟨by omega, h3.2⟩

theorem pathLength_succ (b : Bytes) (start length nodes at_ : Nat) :
    pathLength b start length (nodes + 1) at_ =
      if length < at_ + 4 ∨ b.little (start + at_ + 2) 2 < 4 ∨
          length < at_ + b.little (start + at_ + 2) 2 then none
      else if b.little (start + at_) 2 = 0xff7f then
        if b.little (start + at_ + 2) 2 = 4 then some (at_ + 4) else none
      else pathLength b start length nodes (at_ + b.little (start + at_ + 2) 2) := rfl

/-- Following a path, `f` and `size` being the first and the second half of a node. -/
theorem follow_loop {f size : UInt64 → UInt64} {b : Bytes} {start : Nat} {length : UInt64}
    (lt : length.toNat < 65536)
    (hf : ∀ p : UInt64, p.toNat + 4 ≤ length.toNat → (f p).toNat = b.little (start + p.toNat) 2 ∧
      (size p).toNat = b.little (start + p.toNat + 2) 2) :
    let m' := loop (length / 4 + 1) 0 (put m 6 0) fun p m =>
      if length < p + 4 ∨ size p < 4 ∨ length < p + size p then .stop m
      else if f p = 0xff7f then .stop (put m 6 (if size p = 4 then p + 4 else 0))
      else .again (p + size p) m
    m'.rounds ≤ m.rounds + (length.toNat / 4 + 1) ∧ (∀ j, j ≠ 6 → m'.read j = m.read j) ∧
      match pathLength b start length.toNat (length.toNat / 4 + 1) 0 with
      | none => m'.read 6 = 0
      | some path => 4 ≤ path ∧ path ≤ length.toNat ∧ (m'.read 6).toNat = path := by
  dsimp only
  have most : (length / 4 + 1).toNat = length.toNat / 4 + 1 := by
    simp only [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  generalize length / 4 + 1 = turns at most
  rw [← most]
  generalize hT : pathLength b start length.toNat turns.toNat 0 = T
  refine loop_rule (P := fun left x m' => (∀ j, j ≠ 6 → m'.read j = m.read j) ∧ m'.read 6 = 0 ∧
      x.toNat ≤ length.toNat ∧ m'.rounds + left = m.rounds + turns.toNat ∧
      pathLength b start length.toNat left x.toNat = T)
    (Q := fun m' => m'.rounds ≤ m.rounds + turns.toNat ∧ (∀ j, j ≠ 6 → m'.read j = m.read j) ∧
      match T with
      | none => m'.read 6 = 0
      | some path => 4 ≤ path ∧ path ≤ length.toNat ∧ (m'.read 6).toNat = path) ?_ ?_ ?_
  · rintro left x m' ⟨k, z, le, rs, e⟩
    rw [← e, pathLength_succ]
    have x4 : (x + 4).toNat = x.toNat + 4 := plus (by rw [four_eq]; omega)
    have c1 : length < x + 4 ↔ length.toNat < x.toNat + 4 := by rw [UInt64.lt_iff_toNat_lt, x4]
    by_cases a : length.toNat < x.toNat + 4
    · rw [ite_eq_left (.inl (c1.mpr a)), ite_eq_left (.inl a)]
      exact ⟨by rw [Mem.rounds_tick]; omega, k, z⟩
    · obtain ⟨f1, f2⟩ := hf x (by omega)
      rw [← f1, ← f2]
      generalize f x = kind
      have s2 : (size x).toNat < 65536 := by rw [f2]; exact little_lt _ 2 _
      generalize size x = s at s2
      have xs : (x + s).toNat = x.toNat + s.toNat := plus (by omega)
      have c2 : (length < x + 4 ∨ s < 4 ∨ length < x + s) ↔
          (length.toNat < x.toNat + 4 ∨ s.toNat < 4 ∨ length.toNat < x.toNat + s.toNat) := by
        rw [c1, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, xs, four_eq]
      by_cases a' : length.toNat < x.toNat + 4 ∨ s.toNat < 4 ∨ length.toNat < x.toNat + s.toNat
      · rw [ite_eq_left (c2.mpr a'), ite_eq_left a']
        exact ⟨by rw [Mem.rounds_tick]; omega, k, z⟩
      · rw [ite_eq_right (mt c2.mp a'), ite_eq_right a']
        have c3 : kind = 0xff7f ↔ kind.toNat = 0xff7f := by rw [← UInt64.toNat_inj]; exact Iff.rfl
        have c4 : s = 4 ↔ s.toNat = 4 := by rw [← UInt64.toNat_inj]; exact Iff.rfl
        by_cases d : kind.toNat = 0xff7f
        · rw [ite_eq_left (c3.mpr d), ite_eq_left d]
          have r6 : ∀ v, (put m'.tick 6 v).read 6 = v := fun v => by
            rw [Mem.read_put]; exact ite_eq_left rfl
          refine ⟨by rw [Mem.rounds_put, Mem.rounds_tick]; omega, fun j hj => ?_, ?_⟩
          · rw [Mem.read_put]; exact (ite_eq_right hj).trans (k j hj)
          · rw [r6]
            by_cases e : s.toNat = 4
            · rw [ite_eq_left (c4.mpr e), ite_eq_left e]
              exact ⟨by omega, by omega, x4⟩
            · rw [ite_eq_right (mt c4.mp e), ite_eq_right e]
        · rw [ite_eq_right (mt c3.mp d), ite_eq_right d]
          exact ⟨k, z, by omega, by rw [Mem.rounds_tick]; omega, by rw [xs]⟩
  · rintro x m' ⟨k, z, le, rs, e⟩
    rw [← e]
    exact ⟨by omega, k, z⟩
  · refine ⟨fun j hj => ?_, ?_, Nat.zero_le _, by rw [Mem.rounds_put], hT⟩
    · rw [Mem.read_put]; exact ite_eq_right hj
    · rw [Mem.read_put]; exact ite_eq_left rfl

theorem follow_did (t : Input n) {start length : UInt64} (hs : start.toNat + length.toNat ≤ n.toNat)
    (lt : length.toNat < 65536) :
    (follow t start length m).rounds ≤ m.rounds + (length.toNat / 4 + 1) ∧
      (∀ j, j ≠ 6 → (follow t start length m).read j = m.read j) ∧
      match pathLength t.view start.toNat length.toNat (length.toNat / 4 + 1) 0 with
      | none => (follow t start length m).read 6 = 0
      | some path => 4 ≤ path ∧ path ≤ length.toNat ∧ ((follow t start length m).read 6).toNat = path := by
  have hn := n.toNat_lt
  exact follow_loop (f := fun p => t.half (start + p)) (size := fun p => t.half (start + p + 2)) lt
    fun p hp => by
      have e1 : (start + p).toNat = start.toNat + p.toNat := plus (by omega)
      have e2 : (start + p + 2).toNat = start.toNat + p.toNat + 2 := by
        rw [plus (by rw [e1, two_eq]; omega), e1, two_eq]
      exact ⟨by rw [half_eq t _ (by omega), e1], by rw [half_eq t _ (by omega), e2]⟩

/-! ## The call -/

/-- What the words say. -/
noncomputable def told (m : Mem w) : Answer :=
  if m.read 0 = 0 then .starts ⟨(m.read 1).toNat, (m.read 2).toNat⟩ ⟨(m.read 3).toNat, (m.read 4).toNat⟩
  else if m.read 0 = 1 then .damaged
  else .off

theorem told_damaged : told (put m 0 1) = .damaged := by
  have : (put m 0 1).read 0 = 1 := by rw [Mem.read_put]; exact ite_eq_left rfl
  unfold told
  rw [this]; rfl

theorem told_off : told (put m 0 2) = .off := by
  have : (put m 0 2).read 0 = 2 := by rw [Mem.read_put]; exact ite_eq_left rfl
  unfold told
  rw [this]; rfl

/-- The most rounds of one call. -/
def mostRounds (n : UInt64) : Nat := n.toNat / 2 + 16384

theorem boots_eq (t : Input n) : boots t = Spec.LoadOption.boots t.view := by
  have h := word_eq t 0 (by decide)
  rw [show (0 : UInt64).toNat = 0 from rfl] at h
  unfold boots Spec.LoadOption.boots
  rw [← h, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_mod,
    UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]

theorem read_did (t : Input n) : told (read t m) = Spec.LoadOption.read t.view ∧
    (read t m).rounds ≤ m.rounds + mostRounds n := by
  have hn := n.toNat_lt
  have hl := half_eq t 4 (by decide)
  rw [four_eq] at hl
  have ll := little_lt t.view 2 4
  rw [← hl] at ll
  obtain ⟨a1, a2, a3⟩ := describe_did (m := m) t
  unfold read Spec.LoadOption.read mostRounds
  rw [boots_eq, show t.view.size = n.toNat from rfl, ← hl]
  dsimp only
  generalize describe t m = m1 at a1 a2 a3
  generalize t.half 4 = length at ll
  have w5 : word m1 5 = m1.read 5 := Mem.word_eq ..
  rw [w5]
  split at a3
  next e =>
    rw [ite_eq_left a3, e]
    exact ⟨told_damaged, by rw [Mem.rounds_put]; omega⟩
  next k e =>
    obtain ⟨a3, a4⟩ := a3
    rw [e]
    dsimp only
    generalize m1.read 5 = start at a4
    have z : ¬ start = 0 := by rintro rfl; rw [show (0 : UInt64).toNat = 0 from rfl] at a4; omega
    have left_ : (n - start).toNat = n.toNat - start.toNat := by rw [UInt64.toNat_sub]; omega
    have c : n - start < length ↔ n.toNat < 8 + 2 * k + length.toNat := by
      rw [UInt64.lt_iff_toNat_lt, left_]; omega
    rw [ite_eq_right z]
    by_cases d : n.toNat < 8 + 2 * k + length.toNat
    · rw [ite_eq_left (c.mpr d), ite_eq_left d]
      exact ⟨told_damaged, by rw [Mem.rounds_put]; omega⟩
    rw [ite_eq_right (mt c.mp d), ite_eq_right d]
    obtain ⟨b1, b2, b3⟩ := follow_did (m := m1) t (start := start) (length := length) (by omega) (by omega)
    rw [a4] at b3
    generalize follow t start length m1 = m2 at b1 b2 b3
    have w6 : word m2 6 = m2.read 6 := Mem.word_eq ..
    rw [w6]
    split at b3
    next e' =>
      rw [ite_eq_left b3, e']
      exact ⟨told_damaged, by rw [Mem.rounds_put]; omega⟩
    next path e' =>
      obtain ⟨b3, b4, b5⟩ := b3
      rw [e']
      dsimp only
      generalize m2.read 6 = path' at b5
      rw [ite_eq_right (by rintro rfl; rw [show (0 : UInt64).toNat = 0 from rfl] at b5; omega)]
      by_cases g : Spec.LoadOption.boots t.view = true
      · rw [ite_eq_left g, ite_eq_left g]
        refine ⟨?_, by simp only [Mem.rounds_put]; omega⟩
        have sl : (start + length).toNat = 8 + 2 * k + length.toNat := by rw [plus (by omega), a4]
        have rest : (n - start - length).toNat = n.toNat - (8 + 2 * k + length.toNat) := by
          rw [UInt64.toNat_sub, left_]; omega
        unfold told
        simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        simp only [reduceIte, reduceCtorEq, Nat.reduceEqDiff, a4, b5, rest, sl]
      · rw [ite_eq_right g, ite_eq_right g]
        exact ⟨told_off, by rw [Mem.rounds_put]; omega⟩

/-! ## The promises -/

/-- The linked call `lean_boot_option_read`. Its input is the bytes of an option and what the words
held before. -/
noncomputable def reader : LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64)) Answer where
  specification s i := Spec.LoadOption.read (bytes s.bytes.toNat i.1)
  running s i := told (readCall s.bytes s.words (input s.bytes i.1) (s.mem i.2))
  rounds s i := spent (readCall s.bytes s.words (input s.bytes i.1) (s.mem i.2))
  budget s := mostRounds s.bytes

theorem reader_kept : reader.Promise where
  equal s i := by
    have := (read_did (m := s.mem i.2) (input s.bytes i.1)).1
    rw [input_view] at this
    exact this
  bounded s i := by
    have := (read_did (m := s.mem i.2) (input s.bytes i.1)).2
    rw [show (s.mem i.2).rounds = 0 from rfl, Nat.zero_add] at this
    exact this

/-- Bytes after the end of an option are none. -/
def cut (b : Bytes) : Bytes := bytes b.size b.byte

/-- What the firmware makes of an option. No variable has 2^64 bytes, so there is nothing to run for
one. -/
noncomputable def find (b : Bytes) : Option (Span × Span) :=
  if b.size < 2 ^ 64 then
    match reader.running ⟨.ofNat b.size, 32, by decide⟩ (b.byte, fun _ => 0) with
    | .starts path options => some (path, options)
    | _ => none
  else none

theorem path_right {b : Bytes} {start length : Nat} : ∀ {nodes at_ path : Nat},
    pathLength b start length nodes at_ = some path →
    4 ≤ path ∧ path ≤ length ∧ b.little (start + path - 4) 2 = 0xff7f ∧
      b.little (start + path - 2) 2 = 4 := by
  intro nodes
  induction nodes with
  | zero => intro at_ path h; cases h
  | succ nodes ih =>
    intro at_ path h
    unfold pathLength at h
    dsimp only at h
    split at h
    next => cases h
    next c =>
      split at h
      next d =>
        split at h
        next e =>
          cases h
          refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [show start + (at_ + 4) - 4 = start + at_ by omega]; exact d
          · rw [show start + (at_ + 4) - 2 = start + at_ + 2 by omega]; exact e
        next => cases h
      next => exact ih h

theorem cut_little {b : Bytes} : ∀ {k p : Nat}, p + k ≤ b.size → (cut b).little p k = b.little p k := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro p h
    simp only [Bytes.little]
    rw [ih (by omega)]
    have : (cut b).byte p = b.byte p := ite_eq_left (show p < b.size by omega)
    rw [this]

theorem find_right {b : Bytes} {path options : Span} (h : find b = some (path, options)) :
    ∃ k, 8 + 2 * k ≤ b.size ∧ path.start = 8 + 2 * k ∧ options.start + options.length = b.size ∧
      path.start + path.length ≤ options.start ∧ 4 ≤ path.length ∧
      b.little (path.start + path.length - 4) 2 = 0xff7f ∧
      b.little (path.start + path.length - 2) 2 = 4 ∧ b.little 0 4 % 2 = 1 := by
  unfold find at h
  split at h
  next lt =>
    rw [reader_kept.equal] at h
    have e : (UInt64.ofNat b.size).toNat = b.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]
    have r : reader.specification ⟨.ofNat b.size, 32, by decide⟩ (b.byte, fun _ => 0) =
        Spec.LoadOption.read (cut b) := by
      show Spec.LoadOption.read (bytes (UInt64.ofNat b.size).toNat b.byte) = _
      rw [e]; rfl
    rw [r] at h
    unfold Spec.LoadOption.read at h
    cases c : ending (cut b) with
    | none => rw [c] at h; cases h
    | some k =>
      have hk := (List.find?_range_eq_some.mp c).2.1
      rw [show (cut b).size = b.size from rfl, List.mem_range] at hk
      rw [c, show (cut b).size = b.size from rfl] at h
      dsimp only at h
      by_cases l : b.size < 8 + 2 * k + (cut b).little 4 2
      · rw [ite_eq_left l] at h; cases h
      · rw [ite_eq_right l] at h
        cases d : pathLength (cut b) (8 + 2 * k) ((cut b).little 4 2) ((cut b).little 4 2 / 4 + 1) 0 with
        | none => rw [d] at h; cases h
        | some p =>
          rw [d] at h
          dsimp only at h
          obtain ⟨p1, p2, p3, p4⟩ := path_right d
          by_cases g : Spec.LoadOption.boots (cut b) = true
          · rw [ite_eq_left g] at h
            cases h
            simp only [Spec.LoadOption.boots, decide_eq_true_eq] at g
            have g := g.1
            rw [cut_little (by omega)] at p3 p4 g
            exact ⟨k, by omega, rfl, by dsimp only; omega, by dsimp only; omega, p1, p3, p4, g⟩
          · rw [ite_eq_right g] at h; cases h
  next => cases h

theorem find_kept : LeanBoot.LoadOption.Promise find where
  inside b path options h := by
    obtain ⟨k, h1, h2, h3, h4, -⟩ := find_right h
    exact ⟨by unfold Span.Inside; omega, by unfold Span.Inside; omega, .inl h4⟩
  path_ends b path options h := by
    obtain ⟨k, h1, h2, h3, h4, h5, h6, h7, -⟩ := find_right h
    refine ⟨h5, ?_⟩
    simp only [Bytes.little] at h6 h7
    have b0 := (b.byte (path.start + path.length - 4)).toNat_lt
    have b2 := (b.byte (path.start + path.length - 2)).toNat_lt
    have eq : ∀ {x : UInt8} {y : UInt8}, x.toNat = y.toNat → x = y := UInt8.toNat_inj.mp
    simp only [Bytes.slice, List.range, List.range.loop, List.map_cons, List.map_nil, Nat.add_zero]
    rw [show path.start + path.length - 4 + 2 = path.start + path.length - 2 by omega,
      show path.start + path.length - 4 + 3 = path.start + path.length - 2 + 1 by omega]
    rw [eq (x := b.byte (path.start + path.length - 4)) (y := 0x7f) (by simp; omega),
      eq (x := b.byte (path.start + path.length - 4 + 1)) (y := 0xff) (by simp; omega),
      eq (x := b.byte (path.start + path.length - 2)) (y := 4) (by simp; omega),
      eq (x := b.byte (path.start + path.length - 2 + 1)) (y := 0) (by simp; omega)]
  active b path options h := by
    obtain ⟨k, -, -, -, -, -, -, -, h⟩ := find_right h
    exact h

end LeanBoot.Core.LoadOption

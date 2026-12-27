-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Hii.Lists
import LeanBoot.Refinement.Hii.Numbers
import LeanBoot.DeviceTree.Refinement.Linked

/-!
# Lists of packages: the calls

`caller` is every linked call but one beside its specification. `follower` is the one that finds a
string. It has a budget of its own, since a number can stand for the string of another one.
-/

namespace LeanBoot.Core.Hii

open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Spec.Hii (Question ask answer)
open Mem (word put)

variable {n w : UInt64} {m : Mem w}

/-- What a caller asks, in the words that it hands over. -/
inductive Call where
  /-- Whether a list is good. -/
  | good
  /-- The package at a place. -/
  | package (place : UInt64)
  /-- The next package of a type. -/
  | typed (kind low high place : UInt64)
  /-- What a package of strings holds. -/
  | strings
  /-- The block of a number. -/
  | named (number : UInt64)
  /-- The next font. -/
  | font (place : UInt64)
  /-- The name in a package that is one font. -/
  | face
  /-- A keyboard layout. -/
  | layout (i place : UInt64)

/-- The question that it stands for. -/
def Call.question : Call → Question
  | .good => .good
  | .package place => .package place.toNat
  | .typed kind low high place => .typed kind.toNat low.toNat high.toNat place.toNat
  | .strings => .strings
  | .named number => .named number.toNat
  | .font place => .font place.toNat
  | .face => .face
  | .layout i place => .layout i.toNat place.toNat

/-- How many numbers an answer has. -/
def Call.count : Call → Nat
  | .good => 0
  | .package _ => 2
  | .typed .. => 1
  | .strings => 5
  | .named _ => 10
  | .font _ => 4
  | .face => 1
  | .layout .. => 1

/-- What the words say: word 0 whether there is an answer, and the words after it the answer. -/
noncomputable def said (m : Mem w) (count : Nat) : Option (List Nat) :=
  if m.read 0 = 0 then none else some ((List.range count).map fun i => (m.read (i + 1)).toNat)

theorem said_none {count : Nat} (h : m.read 0 = 0) : said m count = none := ite_eq_left h

theorem said_some {count : Nat} {l : List Nat} (h : m.read 0 = 1)
    (e : (List.range count).map (fun i => (m.read (i + 1)).toNat) = l) : said m count = some l := by
  unfold said
  rw [h, e]; rfl

theorem fits_iff {place : UInt64} : fits n place = true ↔ ¬ (2 ^ 32 ≤ n.toNat ∨ n.toNat < place.toNat) := by
  unfold fits
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- The most rounds of one of these calls. -/
def mostRounds (n : UInt64) : Nat := 5 * n.toNat + 16

/-- That a call answers `A`, and in how many rounds. -/
def Answers (m m' : Mem w) (n : UInt64) (count : Nat) (A : Option (List Nat)) : Prop :=
  said m' count = A ∧ m'.rounds ≤ m.rounds + mostRounds n

theorem ask_none {q : Question} {b : Bytes} (h : 2 ^ 32 ≤ b.size ∨ b.size < q.place) : ask q b = none :=
  ite_eq_left h

theorem ask_some {q : Question} {b : Bytes} (h : ¬ (2 ^ 32 ≤ b.size ∨ b.size < q.place)) :
    ask q b = answer b q := ite_eq_right h

/-- A call that refuses what is too large. -/
theorem guarded {t : Input n} {q : Question} {place : UInt64} {count : Nat} {m' : Mem w}
    (hq : q.place = place.toNat)
    (h : n.toNat < 2 ^ 32 → place.toNat ≤ n.toNat → Answers m m' n count (answer t.view q)) :
    Answers m (if fits n place then m' else put m 0 0) n count (ask q t.view) := by
  unfold ask
  rw [show t.view.size = n.toNat from rfl, hq]
  by_cases d : 2 ^ 32 ≤ n.toNat ∨ n.toNat < place.toNat
  · rw [ite_eq_right (mt fits_iff.mp (not_not_intro d)), ite_eq_left d]
    exact ⟨said_none read_same, by rw [Mem.rounds_put]; unfold mostRounds; omega⟩
  · rw [ite_eq_left (fits_iff.mpr d), ite_eq_right d]
    exact h (by omega) (by omega)

theorem good_call (t : Input n) : Answers m (goodCall n w t m) n 0 (ask .good t.view) := by
  unfold goodCall
  rw [after_eq]
  refine guarded rfl fun hn _ => ?_
  obtain ⟨h1, h2⟩ := good_did (m := m) t hn
  refine ⟨?_, by unfold mostRounds; omega⟩
  unfold answer
  dsimp only
  by_cases d : Spec.Hii.good t.view = true
  · rw [ite_eq_left d]; rw [ite_eq_left d] at h1; exact said_some h1 rfl
  · rw [ite_eq_right d]; rw [ite_eq_right d] at h1; exact said_none h1

theorem package_call (t : Input n) {place : UInt64} :
    Answers m (packageCall n w place t m) n 2 (ask (.package place.toNat) t.view) := by
  have refused : Answers m (put m 0 0) n 2 none :=
    ⟨said_none read_same, by unfold mostRounds; rw [Mem.rounds_put]; omega⟩
  unfold packageCall
  rw [after_eq]
  by_cases d : 2 ^ 32 ≤ n.toNat ∨ n.toNat < place.toNat
  · rw [Bool.eq_false_iff.mpr (mt fits_iff.mp (not_not_intro d)), ask_none d]
    exact refused
  rw [fits_iff.mpr d, ask_some d, Bool.true_and]
  unfold answer
  dsimp only
  rw [(package_eq t (place := place) (by omega)).1]
  by_cases c : package t place = true
  · rw [ite_eq_left c, ite_eq_left c]
    refine ⟨said_some ((read_other (by decide)).trans ((read_other (by decide)).trans read_same)) ?_,
      by unfold mostRounds; simp only [Mem.rounds_put]; omega⟩
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Mem.read_put, UInt64.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]
  · rw [ite_eq_right c, ite_eq_right c]
    exact refused

theorem typed_call (t : Input n) {kind low high place : UInt64} :
    Answers m (typedCall n w kind low high place t m) n 1
      (ask (.typed kind.toNat low.toNat high.toNat place.toNat) t.view) := by
  unfold typedCall
  rw [after_eq]
  refine guarded rfl fun hn hp => ?_
  obtain ⟨h1, h2⟩ := typed_did (m := m) t (kind := kind) (low := low) (high := high) hn hp
  refine ⟨?_, by unfold mostRounds; omega⟩
  unfold answer
  dsimp only
  generalize Spec.Hii.typed t.view kind.toNat low.toNat high.toNat place.toNat = P at h1
  cases P with
  | none => exact said_none h1
  | some p => exact said_some h1.1 (congrArg (fun x => [x]) h1.2)

theorem strings_call (t : Input n) : Answers m (stringsCall n w t m) n 5 (ask .strings t.view) := by
  unfold stringsCall
  rw [after_eq]
  refine guarded rfl fun hn _ => ?_
  obtain ⟨-, h1, h2⟩ := strings_did (m := m) t (p := 0) (stop := n) (by omega) (by decide)
  rw [show (0 : UInt64).toNat = 0 from rfl] at h1 h2
  unfold answer
  dsimp only
  rw [show t.view.size = n.toNat from rfl]
  generalize strings t 0 n m = m1 at h1 h2
  refine ⟨?_, by unfold mostRounds; simp only [Mem.rounds_put]; omega⟩
  generalize Spec.Hii.strings t.view 0 n.toNat = S at h1
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  cases S with
  | none =>
    refine said_none ?_
    simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
    exact h1
  | some s =>
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h1
    refine said_some ?_ ?_
    · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
      exact a0
    · simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Mem.read_put, UInt64.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, a1, a2, a3, a4, a5]

theorem named_call (t : Input n) {number : UInt64} :
    Answers m (namedCall n w number t m) n 10 (ask (.named number.toNat) t.view) := by
  unfold namedCall
  rw [after_eq]
  refine guarded rfl fun hn _ => ?_
  obtain ⟨-, h1, h2⟩ := named_did (m := m) t (number := number) hn
  refine ⟨?_, by unfold mostRounds; omega⟩
  unfold answer
  dsimp only
  generalize Spec.Hii.named t.view number.toNat = A at h1
  cases A with
  | none => exact said_none h1
  | some a =>
    obtain ⟨r0, ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩, r9, r10⟩ := h1
    refine said_some r0 ?_
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Nat.reduceAdd, r1, r2, r3, r4, r5,
      r6, r7, r8, r9, r10]

theorem font_call (t : Input n) {place : UInt64} :
    Answers m (fontCall n w place t m) n 4 (ask (.font place.toNat) t.view) := by
  unfold fontCall
  rw [after_eq]
  refine guarded rfl fun hn hp => ?_
  obtain ⟨h1, h2⟩ := font_did (m := m) t (place := place) hn (by omega)
  refine ⟨?_, by unfold mostRounds; omega⟩
  unfold answer
  dsimp only
  generalize Spec.Hii.font t.view place.toNat = F at h1
  cases F with
  | none => exact said_none h1
  | some f =>
    obtain ⟨r0, r1, r2, r3, r4⟩ := h1
    refine said_some r0 ?_
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Nat.reduceAdd, r1, r2, r3, r4]

theorem face_call (t : Input n) : Answers m (faceCall n w t m) n 1 (ask .face t.view) := by
  unfold faceCall
  rw [after_eq]
  refine guarded rfl fun hn _ => ?_
  obtain ⟨-, h1⟩ := after_did (m := m) t (stop := n) (wide := 2) (also := 0) (count := 1) (place := 26)
    (.inr rfl) (by omega) (by decide)
  unfold answer Spec.Hii.face
  dsimp only
  rw [show t.view.size = n.toNat from rfl]
  generalize after t n 2 0 1 26 m = m1 at h1
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h1 ⊢
  generalize hA : Spec.Hii.after t.view n.toNat 2 0 1 26 = A at h1
  have a0 : ∀ v, (put (put m1 0 v) 1 (m1.read 21)).read 0 = v := fun v =>
    (read_other (by decide)).trans read_same
  cases A with
  | none =>
    refine ⟨said_none ((a0 _).trans (ite_eq_left h1.1)), ?_⟩
    unfold mostRounds; simp only [Mem.rounds_put]; omega
  | some e =>
    obtain ⟨e1, e2, e3, e4⟩ := h1
    refine ⟨said_some ((a0 _).trans (ite_eq_right ?_))
      (congrArg (fun x => [x]) ((congrArg UInt64.toNat read_same).trans e1)), ?_⟩
    · rw [eq_nat, e1]; exact Nat.ne_of_gt (by rw [UInt64.toNat_zero]; omega)
    · have := (texts_some hA).2.2 (by decide)
      unfold mostRounds; simp only [Mem.rounds_put]; omega

theorem layout_call (t : Input n) {i place : UInt64} :
    Answers m (layoutCall n w i place t m) n 1 (ask (.layout i.toNat place.toNat) t.view) := by
  unfold layoutCall
  rw [after_eq]
  have refused : Answers m (put m 0 0) n 1 none :=
    ⟨said_none read_same, by unfold mostRounds; rw [Mem.rounds_put]; omega⟩
  by_cases d : 2 ^ 32 ≤ n.toNat ∨ n.toNat < place.toNat
  · rw [Bool.eq_false_iff.mpr (mt fits_iff.mp (not_not_intro d)), ask_none d]
    exact refused
  rw [fits_iff.mpr d, ask_some d, Bool.true_and]
  unfold answer Spec.Hii.nth
  dsimp only
  rw [← show (t.half 4).toNat = t.view.little 4 2 from half_eq t 4 (by decide),
    show t.view.size = n.toNat from rfl]
  by_cases c : i.toNat < (t.half 4).toNat
  · rw [decide_eq_true (UInt64.lt_iff_toNat_lt.mpr c), ite_eq_left c, Bool.true_and,
      (layout_eq t (stop := n) (place := place) (by omega)).1]
    by_cases g : layout t n place = true
    · rw [ite_eq_left g, ite_eq_left g]
      exact ⟨said_some ((read_other (by decide)).trans read_same)
        (congrArg (fun x => [x]) (congrArg UInt64.toNat read_same)),
        by unfold mostRounds; simp only [Mem.rounds_put]; omega⟩
    · rw [ite_eq_right g, ite_eq_right g]
      exact refused
  · rw [decide_eq_false (mt UInt64.lt_iff_toNat_lt.mp c), ite_eq_right c]
    exact refused

/-! ## The two cores -/

/-- One of the calls, run. -/
def Call.run (c : Call) (t : Input n) (m : Mem w) : Mem w :=
  match c with
  | .good => goodCall n w t m
  | .package place => packageCall n w place t m
  | .typed kind low high place => typedCall n w kind low high place t m
  | .strings => stringsCall n w t m
  | .named number => namedCall n w number t m
  | .font place => fontCall n w place t m
  | .face => faceCall n w t m
  | .layout i place => layoutCall n w i place t m

theorem run_did (c : Call) (t : Input n) : Answers m (c.run t m) n c.count (ask c.question t.view) := by
  cases c with
  | good => exact good_call t
  | package => exact package_call t
  | typed => exact typed_call t
  | strings => exact strings_call t
  | named => exact named_call t
  | font => exact font_call t
  | face => exact face_call t
  | layout => exact layout_call t

/-- The linked calls but the one that finds a string. Their input is the call, the bytes, and what the
words held before. -/
noncomputable def caller : LeanBoot.Core Sizes (Call × (Nat → UInt8) × (Nat → UInt64)) (Option (List Nat)) where
  specification s i := ask i.1.question (bytes s.bytes.toNat i.2.1)
  running s i := said (i.1.run (input s.bytes i.2.1) (s.mem i.2.2)) i.1.count
  rounds s i := spent (i.1.run (input s.bytes i.2.1) (s.mem i.2.2))
  budget s := mostRounds s.bytes

theorem caller_kept : caller.Promise where
  equal s i := by
    have := (run_did (m := s.mem i.2.2) i.1 (input s.bytes i.2.1)).1
    rw [input_view] at this
    exact this
  bounded s i := by
    have := (run_did (m := s.mem i.2.2) i.1 (input s.bytes i.2.1)).2
    rw [show (s.mem i.2.2).rounds = 0 from rfl, Nat.zero_add] at this
    exact this

/-- The most rounds to find a string. -/
def mostFollowed (n : UInt64) : Nat := 0x10000 * (4 * n.toNat + 8)

theorem string_call (t : Input n) {number : UInt64} :
    said (stringCall n w number t m) 4 = ask (.string number.toNat) t.view ∧
      (stringCall n w number t m).rounds ≤ m.rounds + mostFollowed n := by
  unfold stringCall
  rw [after_eq]
  by_cases d : 2 ^ 32 ≤ n.toNat ∨ n.toNat < 0
  · rw [ite_eq_right (mt (fits_iff (place := 0)).mp (not_not_intro d)), ask_none d]
    exact ⟨said_none read_same, Nat.le_add_right _ _⟩
  rw [ite_eq_left ((fits_iff (place := 0)).mpr d), ask_some d]
  unfold answer
  obtain ⟨h1, h2⟩ := string_did (m := m) t (number := number) (by omega)
  dsimp only
  generalize string t number m = m1 at h1 h2
  refine ⟨?_, h2⟩
  generalize Spec.Hii.string t.view number.toNat = T at h1
  simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  cases T with
  | none =>
    refine said_none ?_
    simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
    exact h1
  | some s =>
    obtain ⟨a0, a1, a2, a3, a4⟩ := h1
    refine said_some ?_ ?_
    · simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte]
      exact a0
    · simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Mem.read_put, UInt64.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, a1, a2, a3, a4]

/-- The linked call `lean_boot_hii_string`. Its input is the number, the bytes, and what the words held
before. -/
noncomputable def follower : LeanBoot.Core Sizes (UInt64 × (Nat → UInt8) × (Nat → UInt64)) (Option (List Nat)) where
  specification s i := ask (.string i.1.toNat) (bytes s.bytes.toNat i.2.1)
  running s i := said (stringCall s.bytes s.words i.1 (input s.bytes i.2.1) (s.mem i.2.2)) 4
  rounds s i := spent (stringCall s.bytes s.words i.1 (input s.bytes i.2.1) (s.mem i.2.2))
  budget s := mostFollowed s.bytes

theorem follower_kept : follower.Promise where
  equal s i := by
    have := (string_call (m := s.mem i.2.2) (input s.bytes i.2.1) (number := i.1)).1
    rw [input_view] at this
    exact this
  bounded s i := by
    have := (string_call (m := s.mem i.2.2) (input s.bytes i.2.1) (number := i.1)).2
    rw [show (s.mem i.2.2).rounds = 0 from rfl, Nat.zero_add] at this
    exact this

end LeanBoot.Core.Hii

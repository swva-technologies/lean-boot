-- SPDX-License-Identifier: MIT
import LeanBoot.DeviceTree.Refinement.Linked
import LeanBoot.HashList.Impl
import LeanBoot.HashList.Spec

/-!
# Which hashes are allowed: the linked call

`asker` is the linked call beside its specification.
-/

namespace LeanBoot.Core.HashList

open LeanBoot.Core.DeviceTree (bytes input input_view)
open LeanBoot.Spec.HashList (entry hashes)

variable {n w : UInt64}

/-- The 32 bytes of the hash that four words hold, as SHA-256 leaves them. -/
def held (words : Nat → UInt64) : List UInt8 :=
  (List.range 32).map fun i => .ofNat ((words (i / 8)).toNat / 256 ^ (i % 8))

theorem long_eq (t : Input n) (i : UInt64) (h : i.toNat + 8 ≤ 2 ^ 64) :
    (long t i).toNat = t.view.little i.toNat 8 := by
  have e4 : (i + 4).toNat = i.toNat + 4 := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_ofNat]; omega
  have h0 := word_eq t i (by omega)
  have h4 := word_eq t (i + 4) (by omega)
  have b0 := little_lt t.view 4 i.toNat
  have b4 := little_lt t.view 4 (i.toNat + 4)
  have split : t.view.little i.toNat 8 =
      t.view.little i.toNat 4 + t.view.little (i.toNat + 4) 4 * 4294967296 := by
    simp only [Bytes.little, Nat.add_assoc, Nat.reduceAdd]; omega
  rw [e4] at h4
  simp only [split, long, UInt64.toNat_add, UInt64.toNat_mul, h0, h4, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  omega

/-- A number of 8 bytes is another one exactly if each byte is. -/
theorem little8_iff (b : Bytes) (p : Nat) (x : UInt64) :
    b.little p 8 = x.toNat ↔ ∀ k < 8, b.byte (p + k) = .ofNat (x.toNat / 256 ^ k) := by
  have hx := x.toNat_lt
  have byte : ∀ k, b.byte (p + k) = .ofNat (x.toNat / 256 ^ k) ↔
      (b.byte (p + k)).toNat = x.toNat / 256 ^ k % 256 := fun k => by
    rw [← UInt8.toNat_inj, UInt8.toNat_ofNat']
  have lt : ∀ k, (b.byte (p + k)).toNat < 256 := fun k => (b.byte (p + k)).toNat_lt
  have l0 := lt 0; have l1 := lt 1; have l2 := lt 2; have l3 := lt 3
  have l4 := lt 4; have l5 := lt 5; have l6 := lt 6; have l7 := lt 7
  have all : (∀ k < 8, b.byte (p + k) = .ofNat (x.toNat / 256 ^ k)) ↔
      (b.byte (p + 0)).toNat = x.toNat / 256 ^ 0 % 256 ∧ (b.byte (p + 1)).toNat = x.toNat / 256 ^ 1 % 256 ∧
      (b.byte (p + 2)).toNat = x.toNat / 256 ^ 2 % 256 ∧ (b.byte (p + 3)).toNat = x.toNat / 256 ^ 3 % 256 ∧
      (b.byte (p + 4)).toNat = x.toNat / 256 ^ 4 % 256 ∧ (b.byte (p + 5)).toNat = x.toNat / 256 ^ 5 % 256 ∧
      (b.byte (p + 6)).toNat = x.toNat / 256 ^ 6 % 256 ∧ (b.byte (p + 7)).toNat = x.toNat / 256 ^ 7 % 256 := by
    simp only [byte]
    refine ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
      h 5 (by decide), h 6 (by decide), h 7 (by decide)⟩, fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ k hk => ?_⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with e | e | e | e | e | e | e | e <;> subst e <;> assumption
  rw [all]
  simp only [Bytes.little, Nat.add_assoc, Nat.reduceAdd, Nat.reducePow, Nat.add_zero] at *
  clear all byte lt
  generalize (b.byte p).toNat = c0 at *
  generalize (b.byte (p + 1)).toNat = c1 at *
  generalize (b.byte (p + 2)).toNat = c2 at *
  generalize (b.byte (p + 3)).toNat = c3 at *
  generalize (b.byte (p + 4)).toNat = c4 at *
  generalize (b.byte (p + 5)).toNat = c5 at *
  generalize (b.byte (p + 6)).toNat = c6 at *
  generalize (b.byte (p + 7)).toNat = c7 at *
  generalize x.toNat = y at *
  constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro h; omega

/-- Four numbers that are those of the words are the hash. -/
theorem slice_held (b : Bytes) (p : Nat) (words : Nat → UInt64) :
    b.slice p 32 = held words ↔ ∀ j < 4, b.little (p + 8 * j) 8 = (words j).toNat := by
  unfold Bytes.slice held
  rw [List.map_inj_left]
  simp only [List.mem_range, little8_iff]
  constructor
  · intro h j hj k hk
    have := h (8 * j + k) (by omega)
    rwa [show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega, ← Nat.add_assoc] at this
  · intro h i hi
    have := h (i / 8) (by omega) (i % 8) (by omega)
    rwa [show p + 8 * (i / 8) + i % 8 = p + i by omega] at this

theorem same_did (t : Input n) (at_ : UInt64) (m : Mem w) (h : at_.toNat + 32 ≤ 2 ^ 64) :
    same t at_ m = true ↔ t.view.slice at_.toNat 32 = held m.read := by
  have add : ∀ c : UInt64, c.toNat + 8 ≤ 32 → (long t (at_ + c)).toNat = t.view.little (at_.toNat + c.toNat) 8 :=
    fun c hc => by
      have e : (at_ + c).toNat = at_.toNat + c.toNat := by rw [UInt64.toNat_add]; omega
      rw [long_eq t _ (by omega), e]
  have h0 := long_eq t at_ (by omega)
  have h1 := add 8 (by decide); have h2 := add 16 (by decide); have h3 := add 24 (by decide)
  unfold same
  simp only [Bool.and_eq_true, beq_iff_eq, ← UInt64.toNat_inj, h0, h1, h2, h3, Mem.word_eq]
  rw [slice_held]
  constructor
  · intro ⟨⟨⟨a, b⟩, c⟩, d⟩ j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with e | e | e | e <;> subst e
    · exact a
    · exact b
    · exact c
    · exact d
  · intro x
    exact ⟨⟨⟨x 0 (by decide), x 1 (by decide)⟩, x 2 (by decide)⟩, x 3 (by decide)⟩

theorem held_congr {a b : Nat → UInt64} (h : ∀ i < 4, a i = b i) : held a = held b :=
  List.map_congr_left fun i hi => by
    have := List.mem_range.mp hi
    rw [h (i / 8) (by omega)]

theorem type_low : (0x4092504cc1c41626 : UInt64).toNat = 0x4092504cc1c41626 := by decide

theorem type_high : (0x28439336f941a9ac : UInt64).toNat = 0x28439336f941a9ac := by decide

theorem good_did (t : Input n) : good t = true ↔ Spec.HashList.good t.view = true := by
  have a := long_eq t 0 (by decide); have b := long_eq t 8 (by decide)
  have c := word_eq t 16 (by decide); have d := word_eq t 20 (by decide); have e := word_eq t 24 (by decide)
  have r : (n % 48).toNat = n.toNat % 48 := by rw [UInt64.toNat_mod]; rfl
  unfold good Spec.HashList.good
  rw [decide_eq_true_iff, decide_eq_true_iff, ← UInt64.toNat_inj, ← UInt64.toNat_inj, ← UInt64.toNat_inj, ← UInt64.toNat_inj,
    ← UInt64.toNat_inj, ← UInt64.toNat_inj, type_low, type_high, a, b, c, d, e, r]
  exact Iff.rfl

/-- Word 4 answers yes or no, after so many rounds at most. -/
structure Says (m : Mem w) (yes : Prop) (most : Nat) : Prop where
  /-- It is 1 for yes. -/
  one : yes → m.read 4 = 1
  /-- It is 0 for no. -/
  zero : ¬ yes → m.read 4 = 0
  /-- The rounds. -/
  work : m.rounds ≤ most

/-- The loop looks for the first `i` that a test holds of. `is` says what the test means, for words that agree
with those at the start. The test is a variable, because Lean's kernel would try to run it otherwise. -/
theorem find_did {test : UInt64 → Mem w → Bool} {is : Nat → Prop} {count : UInt64} {m : Mem w}
    (means : ∀ i m', i.toNat < count.toNat → (∀ j < 4, m'.read j = m.read j) → (test i m' = true ↔ is i.toNat))
    (z : m.read 4 = 0) :
    Says (loop count 0 m fun i m => if test i m then .stop (Mem.put m 4 1) else .again (i + 1) m)
      (∃ i < count.toNat, is i) (m.rounds + count.toNat) := by
  have hc := count.toNat_lt
  refine loop_rule (w := w)
    (P := fun left i m' => i.toNat + left = count.toNat ∧ m'.rounds + left ≤ m.rounds + count.toNat ∧
      (∀ j < 4, m'.read j = m.read j) ∧ m'.read 4 = 0 ∧ ∀ j < i.toNat, ¬ is j)
    (Q := fun m' => Says m' (∃ i < count.toNat, is i) (m.rounds + count.toNat)) ?_ ?_ ?_
  · intro left i m' ⟨h1, h2, h3, h4, h5⟩
    have s := means i m'.tick (by omega) h3
    by_cases x : test i m'.tick = true
    · simp only [x, ite_true]
      refine ⟨fun _ => ?_, fun h => absurd ⟨i.toNat, by omega, s.mp x⟩ h, ?_⟩
      · rw [Mem.read_put, ite_eq_left (by decide)]
      · simp only [Mem.rounds_put, Mem.rounds_tick]; omega
    · simp only [x]
      have i1 : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add]; simp only [UInt64.toNat_ofNat]; omega
      refine ⟨by omega, by simp only [Mem.rounds_tick]; omega, h3, h4, fun j hj => ?_⟩
      by_cases y : j = i.toNat
      · subst y; exact mt s.mpr x
      · exact h5 j (by omega)
  · intro i m' ⟨h1, h2, h3, h4, h5⟩
    exact ⟨fun ⟨j, hj, e⟩ => absurd e (h5 j (by omega)), fun _ => h4, h2⟩
  · exact ⟨by simp, Nat.le_refl _, fun _ _ => rfl, z, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

theorem search_did (t : Input n) {count : UInt64} {m : Mem w} (small : 48 * count.toNat + 28 < 2 ^ 64)
    (z : m.read 4 = 0) :
    Says (search t count m) (∃ i < count.toNat, entry t.view i = held m.read) (m.rounds + count.toNat) := by
  unfold search
  refine find_did (count := count) (is := fun i => entry t.view i = held m.read)
    (test := fun i m => same t (44 + 48 * i) m) (fun i m' hi h => ?_) z
  have at_ : (44 + 48 * i).toNat = 28 + 48 * i.toNat + 16 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have s := same_did t (44 + 48 * i) m' (by omega)
  rw [at_, held_congr (b := m.read) h] at s
  exact s

theorem allows_iff {list : Bytes} (g : Spec.HashList.good list = true) (h : List UInt8) :
    Spec.HashList.allows list h = true ↔ ∃ i < list.size / 48, entry list i = h := by
  unfold Spec.HashList.allows hashes
  rw [ite_eq_left g, decide_eq_true_iff, List.mem_map]
  simp only [List.mem_range]

theorem allows_none {list : Bytes} (g : ¬ Spec.HashList.good list = true) (h : List UInt8) :
    ¬ Spec.HashList.allows list h = true := by
  unfold Spec.HashList.allows hashes
  rw [ite_eq_right g]
  simp

theorem good_size {list : Bytes} (g : Spec.HashList.good list = true) : list.size % 48 = 28 := by
  unfold Spec.HashList.good at g
  exact (decide_eq_true_iff.mp g).2.2.2.2.2

/-- The two ways that a list is looked at. The test of its header is a variable for the same reason as above. -/
theorem either {yes : Bool} {a b : Mem w} {p q : Prop} {most : Nat} (h : yes = true ↔ p)
    (ha : p → Says a q most) (hb : ¬ p → Says b q most) : Says (if yes then a else b) q most := by
  by_cases c : p
  · rw [ite_eq_left (h.mpr c)]; exact ha c
  · rw [ite_eq_right (mt h.mp c)]; exact hb c

theorem allows_did (t : Input n) (m : Mem w) :
    Says (allows t m) (Spec.HashList.allows t.view (held m.read) = true) (m.rounds + n.toNat / 48) := by
  have start : ∀ j < 4, (m.put 4 0).read j = m.read j := fun j hj => by
    rw [Mem.read_put]; exact ite_eq_right (by simp only [UInt64.toNat_ofNat]; omega)
  have z : (m.put 4 0).read 4 = 0 := by rw [Mem.read_put]; exact ite_eq_left (by decide)
  have q : (n / 48).toNat = n.toNat / 48 := by
    simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have hn := n.toNat_lt
  have size : t.view.size = n.toNat := rfl
  unfold allows
  refine either (good_did t) (fun c => ?_) (fun c => ?_)
  · have d := search_did t (count := n / 48) (m := m.put 4 0)
      (by have := good_size c; rw [size] at this; omega) z
    rw [held_congr (b := m.read) start, q, Mem.rounds_put] at d
    have a := allows_iff c (held m.read)
    rw [size] at a
    exact ⟨fun h => d.one (a.mp h), fun h => d.zero (mt a.mpr h), d.work⟩
  · exact ⟨fun h => absurd h (allows_none c _), fun _ => z, by rw [Mem.rounds_put]; exact Nat.le_add_right _ _⟩

/-- A call that answers in word 4 whether a list allows a hash, beside the specification. Its input is the list
and the words, with the hash in the first four. The call is a variable, for the same reason as above. -/
noncomputable def answers (call : Sizes → (Nat → UInt8) × (Nat → UInt64) → (w : UInt64) × Mem w) :
    LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64)) Bool where
  specification s i := Spec.HashList.allows (bytes s.bytes.toNat i.1) (held i.2)
  running s i := (call s i).2.read 4 == 1
  rounds s i := (call s i).2.rounds
  budget s := s.bytes.toNat / 48

/-- The linked call `lean_boot_hashes_allow` beside its specification. -/
noncomputable def asker : LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64)) Bool :=
  answers fun s i => ⟨s.words, allowCall s.bytes s.words (input s.bytes i.1) (s.mem i.2)⟩

/-- Said of any memory: with the search in place of `m`, Lean's kernel would run it to see this. -/
theorem after_is (t : Input n) (m : Mem w) : Mem.after t m = m := rfl

theorem allowed (s : Sizes) (i : (Nat → UInt8) × (Nat → UInt64)) :
    Says (allowCall s.bytes s.words (input s.bytes i.1) (s.mem i.2))
      (Spec.HashList.allows (bytes s.bytes.toNat i.1) (held i.2) = true) (s.bytes.toNat / 48) := by
  have d := allows_did (input s.bytes i.1) (s.mem i.2)
  have e : held (s.mem i.2).read = held i.2 := held_congr fun j hj => s.mem_read _ (by omega)
  have r : (s.mem i.2).rounds = 0 := rfl
  rw [input_view, e, r, Nat.zero_add] at d
  unfold allowCall
  rw [after_is]
  exact d

theorem Says.tells {m : Mem w} {yes : Bool} {most : Nat} (d : Says m (yes = true) most) :
    (m.read 4 == 1) = yes := by
  cases yes with
  | true => rw [d.one rfl]; decide
  | false => rw [d.zero (by decide)]; decide

theorem answers_kept {call : Sizes → (Nat → UInt8) × (Nat → UInt64) → (w : UInt64) × Mem w}
    (h : ∀ s i, Says (call s i).2 (Spec.HashList.allows (bytes s.bytes.toNat i.1) (held i.2) = true)
      (s.bytes.toNat / 48)) : (answers call).Promise where
  equal s i := (h s i).tells
  bounded s i := (h s i).work

theorem asker_kept : asker.Promise := answers_kept allowed

end LeanBoot.Core.HashList

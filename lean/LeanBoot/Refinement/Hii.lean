-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.Hii.Calls
import LeanBoot.Refinement.Hii.Part

/-!
# Lists of packages: the promises

`packages` is what the firmware makes of the answers of the linked calls.
-/

namespace LeanBoot.Core.Hii

open LeanBoot.Core.DeviceTree (bytes)
open LeanBoot.Hii (Reader Strings Text Ends Tiled Layouts part)
open LeanBoot.Spec.Hii (Question ask answer tiled seek)

/-! ## Asking -/

/-- Nothing is run for more bytes than 64 bits can count, and no list has as many. -/
noncomputable def look (c : Call) (b : Bytes) : Option (List Nat) :=
  if b.size < 2 ^ 64 then caller.running ⟨.ofNat b.size, 32, by decide⟩ (c, b.byte, fun _ => 0) else none

/-- The same for the call that finds a string. -/
noncomputable def pursue (number : UInt64) (b : Bytes) : Option (List Nat) :=
  if b.size < 2 ^ 64 then follower.running ⟨.ofNat b.size, 32, by decide⟩ (number, b.byte, fun _ => 0) else none

/-- No number that does not fit in a word is asked for. -/
noncomputable def within (k : Nat) (f : UInt64 → Option (List Nat)) : Option (List Nat) :=
  if k < 2 ^ 64 then f (.ofNat k) else none

/-- What the firmware makes of lists and packages. -/
noncomputable def packages : Reader where
  good b := (look .good b).isSome
  package b place := match within place fun p => look (.package p) b with
    | some [kind, next] => some (kind, next)
    | _ => none
  typed b kind low high place := match within kind fun k => within low fun l => within high fun h =>
      within place fun p => look (.typed k l h p) b with
    | some [found] => some found
    | _ => none
  strings b := match look .strings b with
    | some [languages, language, numbers, place, font] => some ⟨languages, language, numbers, place, font⟩
    | _ => none
  named b number := match within number fun k => look (.named k) b with
    | some [place, first, kind, font, from_, count, next, wide, start, end_] =>
      some ⟨place, first, kind, font, from_, count, next, wide, start, end_⟩
    | _ => none
  string b number := match within number fun k => pursue k b with
    | some [wide, font, start, end_] => some ⟨wide, font, start, end_⟩
    | _ => none
  font b place := match within place fun p => look (.font p) b with
    | some [number, form, end_, next] => some ⟨number, form, end_, next⟩
    | _ => none
  face b := match look .face b with
    | some [end_] => some end_
    | _ => none
  layout b i place := match within i fun i => within place fun p => look (.layout i p) b with
    | some [next] => some next
    | _ => none

/-- The bytes that a call sees: after the end there is nothing. -/
def cut (b : Bytes) : Bytes := bytes b.size b.byte

theorem size_eq {k : Nat} (h : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem ask_big {q : Question} {b : Bytes} (h : ¬ b.size < 2 ^ 32) : ask q (cut b) = none :=
  ask_none (.inl (show 2 ^ 32 ≤ b.size by omega))

theorem look_eq (c : Call) (b : Bytes) : look c b = ask c.question (cut b) := by
  unfold look
  by_cases h : b.size < 2 ^ 64
  · rw [ite_eq_left h, caller_kept.equal]
    show ask c.question (bytes (UInt64.ofNat b.size).toNat b.byte) = _
    rw [size_eq h]; rfl
  · rw [ite_eq_right h, ask_big (by omega)]

theorem pursue_eq (number : UInt64) (b : Bytes) : pursue number b = ask (.string number.toNat) (cut b) := by
  unfold pursue
  by_cases h : b.size < 2 ^ 64
  · rw [ite_eq_left h, follower_kept.equal]
    show ask (.string number.toNat) (bytes (UInt64.ofNat b.size).toNat b.byte) = _
    rw [size_eq h]; rfl
  · rw [ite_eq_right h, ask_big (by omega)]

/-- An answer to a question is the specification's, and the bytes are not too many. -/
theorem ask_answer {q : Question} {b : Bytes} {l : List Nat} (h : ask q (cut b) = some l) :
    b.size < 2 ^ 32 ∧ q.place ≤ b.size ∧ answer (cut b) q = some l := by
  unfold ask at h
  split at h
  next => cases h
  next c =>
    have : ¬ (2 ^ 32 ≤ b.size ∨ b.size < q.place) := c
    exact ⟨by omega, by omega, h⟩

theorem cut_byte {b : Bytes} {i : Nat} (h : i < b.size) : (cut b).byte i = b.byte i := ite_eq_left h

theorem cut_little {b : Bytes} : ∀ {k i : Nat}, i + k ≤ b.size → (cut b).little i k = b.little i k := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro i h
    simp only [Bytes.little]
    rw [ih (by omega), cut_byte (by omega)]

theorem cut_ends {b : Bytes} {wide start end_ : Nat} (h : Ends (cut b) wide start end_) : Ends b wide start end_ := by
  obtain ⟨hw, le, k, e, z, no⟩ := h
  have le : end_ ≤ b.size := le
  have last : start + wide * k + wide ≤ b.size := by rw [Nat.mul_succ] at e; omega
  refine ⟨hw, le, k, e, by rw [← cut_little last]; exact z, fun i hi => ?_⟩
  rw [← cut_little (by have := Nat.mul_le_mul_left wide (Nat.le_of_lt hi); omega)]
  exact no i hi

theorem cut_part {b : Bytes} {p len : Nat} (h : p + len ≤ b.size) : Within (cut b) (cut (part b ⟨p, len⟩)) p len :=
  fun i hi => by
    rw [cut_byte (b := part b ⟨p, len⟩) hi, cut_byte (by omega)]; rfl

/-! ## What each answer is -/

variable {b : Bytes}

theorem good_is (h : packages.good b = true) : Spec.Hii.good (cut b) = true ∧ b.size < 2 ^ 32 := by
  unfold packages at h
  dsimp only at h
  rw [look_eq] at h
  obtain ⟨l, e⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨h1, -, h3⟩ := ask_answer e
  refine ⟨?_, h1⟩
  unfold answer Call.question at h3
  dsimp only at h3
  split at h3
  next g => exact g
  next => cases h3

theorem package_is {place : Nat} (h : b.size < 2 ^ 32) : packages.package b place =
    (Spec.Hii.package (cut b) place).map fun f => (f.kind, f.next) := by
  have far : b.size < place → Spec.Hii.package (cut b) place = none := fun g =>
    ite_eq_left (.inl (show b.size < place + 4 by omega))
  unfold packages within
  dsimp only
  by_cases c : place < 2 ^ 64
  · rw [ite_eq_left c, look_eq]
    unfold Call.question
    dsimp only
    rw [size_eq c]
    by_cases d : b.size < place
    · rw [ask_none (.inr d), far d]; rfl
    · rw [ask_some (show ¬ (2 ^ 32 ≤ b.size ∨ b.size < place) by omega)]
      unfold answer
      dsimp only
      cases Spec.Hii.package (cut b) place <;> rfl
  · rw [ite_eq_right c, far (by omega)]; rfl

theorem package_some {place kind next : Nat} (h : packages.package b place = some (kind, next)) :
    Spec.Hii.package (cut b) place = some ⟨kind, next⟩ ∧ b.size < 2 ^ 32 := by
  by_cases c : b.size < 2 ^ 32
  · rw [package_is c] at h
    cases e : Spec.Hii.package (cut b) place with
    | none => rw [e] at h; cases h
    | some f => rw [e] at h; cases h; exact ⟨rfl, c⟩
  · unfold packages within at h
    dsimp only at h
    by_cases d : place < 2 ^ 64
    · rw [ite_eq_left d, look_eq, ask_big (by omega)] at h; cases h
    · rw [ite_eq_right d] at h; cases h

theorem strings_is (h : b.size < 2 ^ 32) : packages.strings b =
    (Spec.Hii.strings (cut b) 0 b.size).map fun s => ⟨s.languages, s.language, s.numbers, s.place, s.font⟩ := by
  unfold packages
  dsimp only
  rw [look_eq, ask_some (show ¬ (2 ^ 32 ≤ b.size ∨ b.size < 0) by omega)]
  unfold answer Call.question
  dsimp only
  rw [show (cut b).size = b.size from rfl]
  cases Spec.Hii.strings (cut b) 0 b.size <;> rfl

theorem strings_big (h : ¬ b.size < 2 ^ 32) : packages.strings b = none := by
  unfold packages
  dsimp only
  rw [look_eq, ask_big (by omega)]

theorem named_far {number : Nat} (h : 0x10000 ≤ number) : Spec.Hii.named b number = none := by
  cases e : Spec.Hii.named b number with
  | none => rfl
  | some a => have := (named_right e).among; omega

theorem string_far {number : Nat} (h : 0x10000 ≤ number) : Spec.Hii.string b number = none := by
  rw [string_succ, named_far h]

theorem named_is {number : Nat} (h : b.size < 2 ^ 32) : packages.named b number =
    (Spec.Hii.named (cut b) number).map fun a => ⟨a.place, a.first, a.found.kind, a.found.font, a.found.from_,
      a.found.count, a.found.next, a.found.wide, a.start, a.end_⟩ := by
  unfold packages within
  dsimp only
  by_cases c : number < 2 ^ 64
  · rw [ite_eq_left c, look_eq]
    unfold Call.question
    dsimp only
    rw [size_eq c, ask_some (show ¬ (2 ^ 32 ≤ b.size ∨ b.size < 0) by omega)]
    unfold answer
    dsimp only
    cases Spec.Hii.named (cut b) number <;> rfl
  · rw [ite_eq_right c, named_far (by omega)]; rfl

theorem string_is {number : Nat} (h : b.size < 2 ^ 32) : packages.string b number =
    (Spec.Hii.string (cut b) number).map fun s => ⟨s.wide, s.font, s.start, s.end_⟩ := by
  unfold packages within
  dsimp only
  by_cases c : number < 2 ^ 64
  · rw [ite_eq_left c, pursue_eq, size_eq c, ask_some (show ¬ (2 ^ 32 ≤ b.size ∨ b.size < 0) by omega)]
    unfold answer
    dsimp only
    cases Spec.Hii.string (cut b) number <;> rfl
  · rw [ite_eq_right c, string_far (by omega)]; rfl

theorem named_big {number : Nat} (h : ¬ b.size < 2 ^ 32) : packages.named b number = none := by
  unfold packages within
  dsimp only
  by_cases c : number < 2 ^ 64
  · rw [ite_eq_left c, look_eq, ask_big (by omega)]
  · rw [ite_eq_right c]

theorem string_big {number : Nat} (h : ¬ b.size < 2 ^ 32) : packages.string b number = none := by
  unfold packages within
  dsimp only
  by_cases c : number < 2 ^ 64
  · rw [ite_eq_left c, pursue_eq, ask_big (by omega)]
  · rw [ite_eq_right c]

theorem layout_is {i place : Nat} (h : b.size < 2 ^ 32) (hi : i < 2 ^ 64) (hp : place ≤ b.size) :
    packages.layout b i place = Spec.Hii.nth (cut b) i place := by
  unfold packages within
  dsimp only
  have c : place < 2 ^ 64 := by omega
  rw [ite_eq_left hi, ite_eq_left c, look_eq]
  unfold Call.question
  dsimp only
  rw [size_eq hi, size_eq c, ask_some (show ¬ (2 ^ 32 ≤ b.size ∨ b.size < place) by omega)]
  unfold answer
  dsimp only
  cases Spec.Hii.nth (cut b) i place <;> rfl

theorem layout_some {i place next : Nat} (h : packages.layout b i place = some next) :
    Spec.Hii.layout (cut b) b.size place = some next := by
  unfold packages within at h
  dsimp only at h
  by_cases c : i < 2 ^ 64
  case neg => rw [ite_eq_right c] at h; cases h
  by_cases d : place < 2 ^ 64
  case neg => rw [ite_eq_left c, ite_eq_right d] at h; cases h
  rw [ite_eq_left c, ite_eq_left d, look_eq] at h
  unfold Call.question at h
  dsimp only at h
  rw [size_eq c, size_eq d] at h
  split at h
  next found e =>
    cases h
    obtain ⟨-, -, e⟩ := ask_answer e
    unfold answer Spec.Hii.nth at e
    dsimp only at e
    split at e
    next =>
      cases g : Spec.Hii.layout (cut b) b.size place with
      | none => rw [show (cut b).size = b.size from rfl, g] at e; cases e
      | some k => rw [show (cut b).size = b.size from rfl, g] at e; cases e; rfl
    next => cases e
  next => cases h

theorem typed_some {kind low high place found : Nat} (h : packages.typed b kind low high place = some found) :
    seek (cut b) kind low high (b.size / 4 + 1) place = some found ∧ b.size < 2 ^ 32 := by
  unfold packages within at h
  dsimp only at h
  by_cases c1 : kind < 2 ^ 64
  case neg => rw [ite_eq_right c1] at h; cases h
  by_cases c2 : low < 2 ^ 64
  case neg => rw [ite_eq_left c1, ite_eq_right c2] at h; cases h
  by_cases c3 : high < 2 ^ 64
  case neg => rw [ite_eq_left c1, ite_eq_left c2, ite_eq_right c3] at h; cases h
  by_cases c4 : place < 2 ^ 64
  case neg => rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left c3, ite_eq_right c4] at h; cases h
  rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left c3, ite_eq_left c4, look_eq] at h
  unfold Call.question at h
  dsimp only at h
  rw [size_eq c1, size_eq c2, size_eq c3, size_eq c4] at h
  split at h
  next k e =>
    cases h
    obtain ⟨hs, -, e⟩ := ask_answer e
    unfold answer Spec.Hii.typed at e
    dsimp only at e
    rw [show (cut b).size = b.size from rfl] at e
    cases g : seek (cut b) kind low high (b.size / 4 + 1) place with
    | none => rw [g] at e; cases e
    | some k => rw [g] at e; cases e; exact ⟨rfl, hs⟩
  next => cases h

theorem font_some {place : Nat} {f : LeanBoot.Hii.Font} (h : packages.font b place = some f) :
    Spec.Hii.font (cut b) place = some (f.number, f.form, f.end_, f.next) := by
  unfold packages within at h
  dsimp only at h
  by_cases c : place < 2 ^ 64
  case neg => rw [ite_eq_right c] at h; cases h
  rw [ite_eq_left c, look_eq] at h
  unfold Call.question at h
  dsimp only at h
  rw [size_eq c] at h
  split at h
  next e =>
    cases h
    obtain ⟨-, -, e⟩ := ask_answer e
    unfold answer at e
    dsimp only at e
    cases g : Spec.Hii.font (cut b) place with
    | none => rw [g] at e; cases e
    | some k => obtain ⟨k1, k2, k3, k4⟩ := k; rw [g] at e; cases e; rfl
  next => cases h

theorem face_some {end_ : Nat} (h : packages.face b = some end_) : Spec.Hii.face (cut b) = some end_ := by
  unfold packages at h
  dsimp only at h
  rw [look_eq] at h
  split at h
  next e =>
    cases h
    obtain ⟨-, -, e⟩ := ask_answer e
    unfold answer Call.question at e
    dsimp only at e
    cases g : Spec.Hii.face (cut b) with
    | none => rw [g] at e; cases e
    | some k => rw [g] at e; cases e; rfl
  next => cases h

/-! ## The promises -/

theorem package_right {place kind next : Nat} (h : Spec.Hii.package (cut b) place = some ⟨kind, next⟩) :
    kind = (b.byte (place + 3)).toNat ∧ place + 4 ≤ next ∧ next ≤ b.size ∧ (kind = 1 → place + 20 ≤ next) := by
  unfold Spec.Hii.package at h
  dsimp only at h
  split at h
  next => cases h
  next c =>
    have c : ¬ (b.size < place + 4 ∨ (cut b).little place 3 < 4 ∨ b.size < place + (cut b).little place 3 ∨
      (cut b).little (place + 3) 1 = 1 ∧ (cut b).little place 3 < 20) := c
    cases h
    refine ⟨?_, by omega, by omega, fun g => by omega⟩
    rw [cut_little (by omega)]
    simp only [Bytes.little]; omega

theorem layouts_right {b : Bytes} {total : Nat} (hs : b.size < 2 ^ 32) (ht : (cut b).little 4 2 = total)
    (lt : total < 65536) : ∀ {count i place : Nat}, i + count = total → place ≤ b.size →
      Spec.Hii.layouts (cut b) b.size count place = true → Layouts (packages.layout b) count i place := by
  intro count
  induction count with
  | zero => intros; trivial
  | succ count ih =>
    intro i place e le h
    rw [layouts_succ] at h
    split at h
    next => cases h
    next next g =>
      refine ⟨next, ?_, ih (by omega) ?_ h⟩
      · rw [layout_is hs (by omega) le]
        unfold Spec.Hii.nth
        rw [ht, ite_eq_left (by omega)]; exact g
      · unfold Spec.Hii.layout at g
        split at g
        next => cases g
        next => cases g; omega

theorem tiled_right (hs : b.size < 2 ^ 32) : ∀ {turns place : Nat}, tiled (cut b) turns place = true →
    Tiled packages b place := by
  intro turns
  induction turns with
  | zero => intro place h; cases h
  | succ turns ih =>
    intro place h
    rw [tiled_succ] at h
    split at h
    next => cases h
    next f e =>
    obtain ⟨kind, next⟩ := f
    have here : packages.package b place = some (kind, next) := by rw [package_is hs, e]; rfl
    obtain ⟨-, r1, r2, -⟩ := package_right e
    dsimp only at h
    split at h
    next k =>
      have := of_decide_eq_true h
      subst k
      rw [show next = b.size from this] at here
      exact .last here
    next k =>
    split at h
    next r =>
      have len : place + (next - place) = next := by omega
      have wi : Within (cut b) (cut (part b ⟨place, next - place⟩)) place (next - place) := cut_part (by omega)
      have ps : (part b ⟨place, next - place⟩).size < 2 ^ 32 := show next - place < 2 ^ 32 by omega
      unfold Spec.Hii.readable at r
      split at r
      next => cases r
      next z =>
      refine .more here k z (fun k4 => ?_) (fun k9 => ?_) (ih h)
      · rw [ite_eq_left k4] at r
        rw [strings_is ps, Option.isSome_map]
        refine strings_same wi ?_ (show (Spec.Hii.strings (cut b) place (place + (next - place))).isSome = true by
          rw [len]; exact r)
        -- The languages start at 46, so there are as many bytes.
        apply Classical.byContradiction
        intro short
        have short : ¬ 12 ≤ next - place := short
        obtain ⟨s, e⟩ := Option.isSome_iff_exists.mp r
        unfold Spec.Hii.strings at e
        split at e
        next => cases e
        next c =>
        split at e
        next => cases e
        next l el =>
          have := (texts_some el).2.2 (by decide)
          omega
      · rw [ite_eq_right (by omega), ite_eq_left k9] at r
        unfold Spec.Hii.keyboard at r
        obtain ⟨r3, r4⟩ := of_decide_eq_true r
        have cnt : (cut b).little (place + 4) 2 = b.little (place + 4) 2 := cut_little (by omega)
        have lt := little_lt b 2 (place + 4)
        rw [cnt, ← len, layouts_same wi] at r4
        exact layouts_right ps ((wi.little (by omega)).symm.trans cnt) lt (Nat.zero_add _)
          (show 6 ≤ next - place by omega) r4
    next => cases h

theorem seek_right {kind low high : Nat} : ∀ {turns place found : Nat},
    seek b kind low high turns place = some found → place ≤ found ∧ kind ≠ 0xdf ∧
      (∃ next, Spec.Hii.package b found = some ⟨kind, next⟩) ∧
      (kind = 1 → b.little (found + 4) 8 = low ∧ b.little (found + 12) 8 = high) := by
  intro turns
  induction turns with
  | zero => intro place found h; cases h
  | succ turns ih =>
    intro place found h
    rw [seek_succ] at h
    split at h
    next => cases h
    next f e =>
    split at h
    next => cases h
    next k =>
    split at h
    next g =>
      cases h
      obtain ⟨g1, g2⟩ := g
      subst g1
      exact ⟨Nat.le_refl _, k, ⟨_, e⟩, g2⟩
    next =>
      have far : place ≤ f.next := by
        unfold Spec.Hii.package at e
        dsimp only at e
        split at e
        next => cases e
        next => cases e; exact Nat.le_add_right _ _
      obtain ⟨g1, g2⟩ := ih h
      exact ⟨Nat.le_trans far g1, g2⟩

theorem strings_right {s : Spec.Hii.Strings} (h : Spec.Hii.strings (cut b) 0 b.size = some s) :
    46 ≤ s.language ∧ s.language ≤ s.languages ∧ s.languages < b.size ∧
      b.byte s.languages = 0 ∧ (b.byte s.language = 0 ∨ b.byte s.language = 0x3b) ∧
      (∀ i, 46 ≤ i → i < s.languages → b.byte i ≠ 0) ∧ (∀ i, 46 ≤ i → i < s.language → b.byte i ≠ 0x3b) ∧
      s.place < b.size ∧ b.byte s.place = 0 ∧ 1 ≤ s.numbers ∧ s.numbers ≤ 0x10000 ∧ s.font < 256 := by
  have one : ∀ {i : Nat}, i < b.size → (cut b).little i 1 = (b.byte i).toNat := fun hi => by
    simp only [Bytes.little]; rw [cut_byte hi]; omega
  have is_ : ∀ {i : Nat} {k : UInt8}, i < b.size → ((cut b).little i 1 = k.toNat ↔ b.byte i = k) := fun hi => by
    rw [one hi, UInt8.toNat_inj]
  unfold Spec.Hii.strings at h
  split at h
  next => cases h
  next c =>
  split at h
  next => cases h
  next l el =>
  split at h
  next => cases h
  next f ef =>
  dsimp only at h
  split at h
  next k =>
    cases h
    obtain ⟨l0, i, l1, l2, l3⟩ := texts_one el
    obtain ⟨f0, j, f1, f2, f3⟩ := texts_one ef
    simp only [Nat.zero_add, Nat.one_mul] at l1 l2 l3 f1 f2 f3
    obtain ⟨g1, g2, g3, g4, g5⟩ := walk_end k (by decide) (by decide)
    have z0 : (cut b).little (46 + i) 1 = 0 := l2.elim id id
    have ji : j ≤ i := Nat.not_lt.mp fun g => (f3 i g).1 z0
    dsimp only
    rw [l1, f1, show 46 + (i + 1) - 1 = 46 + i by omega, show 46 + (j + 1) - 1 = 46 + j by omega]
    refine ⟨by omega, by omega, by omega, (is_ (k := 0) (by omega)).mp z0, ?_, fun q q1 q2 => ?_,
      fun q q1 q2 => ?_, g4, (is_ (k := 0) g4).mp g5, g1, g2, g3⟩
    · exact f2.imp (is_ (k := 0) (by omega)).mp (is_ (k := 0x3b) (by omega)).mp
    · have := (l3 (q - 46) (by omega)).1
      rw [show 46 + (q - 46) = q by omega] at this
      exact fun g => this ((is_ (k := 0) (by omega)).mpr g)
    · have := (f3 (q - 46) (by omega)).2
      rw [show 46 + (q - 46) = q by omega] at this
      exact fun g => this ((is_ (k := 0x3b) (by omega)).mpr g)
  next => cases h

theorem numbers_right {s : Spec.Hii.Strings} (h : Spec.Hii.strings (cut b) 0 b.size = some s) (number : Nat) :
    (Spec.Hii.named (cut b) number).isSome = true ↔ 1 ≤ number ∧ number < s.numbers := by
  unfold Spec.Hii.strings at h
  split at h
  next => cases h
  next =>
  split at h
  next => cases h
  next =>
  split at h
  next => cases h
  next =>
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i k
  cases h
  have w := walk_number (number := number) (top' := 0) (Nat.le_refl 1) k
  dsimp only
  refine Iff.trans ⟨fun g => ?_, fun g => ?_⟩ w
  · obtain ⟨a, e⟩ := Option.isSome_iff_exists.mp g
    apply Classical.byContradiction
    intro no
    unfold Spec.Hii.named at e
    dsimp only at e
    rw [ite_eq_right (show ¬ (Spec.Hii.go (cut b) (cut b).size number 0 _).kind = 2 from no)] at e
    cases e
  · obtain ⟨a, e, -⟩ := named_known (b := cut b) g
    rw [e]; rfl

theorem packages_kept : LeanBoot.Hii.Promise packages where
  package_inside b place kind next h := package_right (package_some h).1
  good_right b h := by
    obtain ⟨g, hs⟩ := good_is h
    unfold Spec.Hii.good at g
    obtain ⟨g1, g2⟩ := of_decide_eq_true g
    have g1 : (cut b).little 16 4 = b.size := g1
    have big : 20 ≤ b.size := by
      apply Classical.byContradiction
      intro short
      rw [show (cut b).size / 4 + 1 = (cut b).size / 4 + 1 from rfl, tiled_succ] at g2
      rw [show Spec.Hii.package (cut b) 20 = none from ite_eq_left (.inl (show b.size < 24 by omega))] at g2
      cases g2
    rw [cut_little (by omega)] at g1
    exact ⟨g1, tiled_right hs g2⟩
  typed_right b kind low high place found h := by
    obtain ⟨s, hs⟩ := typed_some h
    obtain ⟨h1, h2, ⟨next, h3⟩, h4⟩ := seek_right s
    obtain ⟨-, -, r1, r2⟩ := package_right h3
    refine ⟨h1, h2, ⟨next, by rw [package_is hs, h3]; rfl⟩, fun k => ?_⟩
    have := r2 k
    rw [← cut_little (b := b) (by omega), ← cut_little (b := b) (by omega)]
    exact h4 k
  strings_right b all h := by
    by_cases hs : b.size < 2 ^ 32
    · rw [strings_is hs] at h
      obtain ⟨s, e, rfl⟩ := Option.map_eq_some_iff.mp h
      exact strings_right e
    · rw [strings_big hs] at h; cases h
  numbers_right b all h number := by
    by_cases hs : b.size < 2 ^ 32
    · rw [strings_is hs] at h
      obtain ⟨s, e, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [named_is hs, Option.isSome_map]
      exact numbers_right e number
    · rw [strings_big hs] at h; cases h
  named_right b number a h := by
    by_cases hs : b.size < 2 ^ 32
    · rw [named_is hs] at h
      obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨am, so, te⟩ := named_right e
      obtain ⟨g, sa, eq, -⟩ := so.head
      refine ⟨am.2.1, am.2.2.1, am.2.2.2, so.next.1, so.next.2, by dsimp only; rw [eq]; exact sa.font, fun k => ?_⟩
      obtain ⟨t1, t2, t3⟩ := te k
      exact ⟨t1, t2, cut_ends t3⟩
    · rw [named_big hs] at h; cases h
  string_right b number text h := by
    by_cases hs : b.size < 2 ^ 32
    · rw [string_is hs] at h
      obtain ⟨s, e, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := follow_right e
      exact ⟨cut_ends h1, h2⟩
    · rw [string_big hs] at h; cases h
  string_same b number a h := by
    by_cases hs : b.size < 2 ^ 32
    · rw [named_is hs] at h
      obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [string_is hs, string_is hs, string_succ, e]
      dsimp only
      by_cases k : a.found.kind = 2
      · rw [ite_eq_left k, ite_eq_left k]; rfl
      rw [ite_eq_right k, ite_eq_right k]
      by_cases k' : a.found.kind = 3
      · rw [ite_eq_left k', ite_eq_left k']
      · rw [ite_eq_right k', ite_eq_right k']; rfl
    · rw [named_big hs] at h; cases h
  string_none b number h := by
    by_cases hs : b.size < 2 ^ 32
    · rw [named_is hs, Option.map_eq_none_iff] at h
      rw [string_is hs, string_succ, h]; rfl
    · exact string_big hs
  font_right b place f h := by
    obtain ⟨h1, h2, h3, h4⟩ := font_right (font_some h)
    exact ⟨h1, h2, cut_ends h3, h4⟩
  face_right b end_ h := cut_ends (ends_right (.inr rfl) (Nat.le_refl _) (face_some h))
  layout_inside b i place next h := by
    have h := layout_some h
    unfold Spec.Hii.layout at h
    split at h
    next => cases h
    next => cases h; omega

end LeanBoot.Core.Hii

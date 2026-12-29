-- SPDX-License-Identifier: MIT
import LeanBoot.Memory.Refinement
import LeanBoot.Text.Refinement
import LeanBoot.Variables.Impl
import LeanBoot.Variables.Spec

/-!
# Variables: what their words hold

Bytes as words and back, and a variable as a list of words. Then what one load and one store of the
running code does to such a list.
-/

namespace LeanBoot.Core.Variables

open LeanBoot.Spec.Variables

/-! ## Bytes and words -/

theorem digits_lt {f : Nat → Nat} (h : ∀ k, f k < 256) : digits f < 2 ^ 64 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  unfold digits; omega

theorem digits_get {f : Nat → Nat} (h : ∀ k, f k < 256) {k : Nat} (hk : k < 8) :
    digits f / 2 ^ (k * 8) % 256 = f k := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  unfold digits
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [Nat.reduceMul, Nat.reducePow]; omega

theorem byteAt_lt (l : List UInt8) (i : Nat) : byteAt l i < 256 := (l.getD i 0).toNat_lt

/-- Byte `k` of a word. -/
def byteOf (x : UInt64) (k : Nat) : Nat := x.toNat / 2 ^ (k * 8) % 256

theorem byteOf_packed (l : List UInt8) (i : Nat) : byteOf (packed l (i / 8)) (i % 8) = byteAt l i := by
  have lt := digits_lt fun k => byteAt_lt l (8 * (i / 8) + k)
  unfold byteOf packed
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt,
    digits_get (fun k => byteAt_lt l (8 * (i / 8) + k)) (Nat.mod_lt _ (by decide)), Nat.div_add_mod]

@[simp] theorem pack_length (l : List UInt8) : (pack l).length = wordsFor l.length := by simp [pack]

theorem byteAt_eq {l l' : List UInt8} (h : l.length = l'.length)
    (e : ∀ i < l.length, byteAt l i = byteAt l' i) : l = l' := by
  refine List.ext_getElem h fun i h1 h2 => ?_
  have := e i h1
  unfold byteAt at this
  rw [UInt8.toNat_inj] at this
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

/-- Two texts of the same length are the same if their words are. -/
theorem packed_eq {l l' : List UInt8} (h : l.length = l'.length)
    (e : ∀ j < wordsFor l.length, packed l j = packed l' j) : l = l' := by
  refine byteAt_eq h fun i hi => ?_
  rw [← byteOf_packed, ← byteOf_packed, e (i / 8) (by unfold wordsFor; omega)]

/-! ## Words of the memory -/

variable {w : UInt64} {m m' : Mem w}

/-- The words from place `p` on are these. -/
def Holds (m : Mem w) (p : Nat) (l : List UInt64) : Prop :=
  ∀ j, (h : j < l.length) → m.read (32 + p + j) = l[j]

theorem holds_append {p : Nat} {a b : List UInt64} :
    Holds m p (a ++ b) ↔ Holds m p a ∧ Holds m (p + a.length) b := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [h j (by simp; omega), List.getElem_append_left hj]
    · have := h (a.length + j) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      rw [show 32 + (p + a.length) + j = 32 + p + (a.length + j) by omega, this]
      simp
  · rintro ⟨h, h'⟩ j hj
    by_cases c : j < a.length
    · rw [List.getElem_append_left c]; exact h j c
    · rw [List.getElem_append_right (by omega), ← h' (j - a.length) (by simp at hj; omega)]
      congr 1; omega

theorem Holds.same {p : Nat} {l : List UInt64} (h : Holds m p l)
    (e : ∀ j, p ≤ j → j < p + l.length → m'.read (32 + j) = m.read (32 + j)) : Holds m' p l :=
  fun j hj => by rw [Nat.add_assoc, e (p + j) (by omega) (by omega), ← Nat.add_assoc, h j hj]

@[simp] theorem encode_length (e : Entry) : (encode e).length = e.size := by
  simp [encode, Entry.size]; omega

@[simp] theorem encodeAll_length (l : List Entry) : (encodeAll l).length = total l := by
  simp only [encodeAll, List.length_flatMap, total]
  congr 1; funext; simp

@[simp] theorem total_append (a b : List Entry) : total (a ++ b) = total a + total b := by
  simp [total]

@[simp] theorem total_cons (e : Entry) (l : List Entry) : total (e :: l) = e.size + total l := by
  simp [total]

@[simp] theorem total_nil : total [] = 0 := rfl

theorem encodeAll_append (a b : List Entry) : encodeAll (a ++ b) = encodeAll a ++ encodeAll b := by
  simp [encodeAll]

theorem encodeAll_cons (e : Entry) (l : List Entry) : encodeAll (e :: l) = encode e ++ encodeAll l := by
  simp [encodeAll]

theorem size_pos (e : Entry) : 5 ≤ e.size := by unfold Entry.size; omega

theorem total_length (l : List Entry) : 5 * l.length ≤ total l := by
  induction l with
  | nil => simp
  | cons e l ih => have := size_pos e; simp only [List.length_cons, total_cons]; omega

/-- What the words of a variable at `p` say. -/
structure Fields (m : Mem w) (p : Nat) (e : Entry) : Prop where
  /-- The first half of its GUID. -/
  first : m.read (32 + p) = e.vendor.1
  /-- The second. -/
  second : m.read (32 + (p + 1)) = e.vendor.2
  /-- How long its name is. -/
  nameLength : m.read (32 + (p + 2)) = .ofNat e.name.length
  /-- How long its data is. -/
  dataLength : m.read (32 + (p + 3)) = .ofNat e.data.length
  /-- Its attributes. -/
  attributes : m.read (32 + (p + 4)) = e.attributes
  /-- Its name. -/
  name : ∀ j < wordsFor e.name.length, m.read (32 + (p + 5 + j)) = packed e.name j
  /-- Its data. -/
  data : ∀ j < wordsFor e.data.length,
    m.read (32 + (p + 5 + wordsFor e.name.length + j)) = packed e.data j

theorem holds_encode {p : Nat} {e : Entry} : Holds m p (encode e) ↔ Fields m p e := by
  unfold encode
  rw [holds_append, holds_append]
  constructor
  · rintro ⟨h, hn, hd⟩
    refine ⟨h 0 (by simp), h 1 (by simp), h 2 (by simp), h 3 (by simp), h 4 (by simp),
      fun j hj => ?_, fun j hj => ?_⟩
    · have := hn j (by simpa using hj)
      simp only [List.length_cons, List.length_nil, pack, List.getElem_map, List.getElem_range] at this
      rw [← this]; congr 1; omega
    · have := hd j (by simpa using hj)
      simp only [List.length_cons, List.length_nil, pack_length] at this
      simp only [pack, List.getElem_map, List.getElem_range] at this
      rw [← this]; congr 1; omega
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · match j, hj with
      | 0, _ => exact h.first
      | 1, _ => exact h.second
      | 2, _ => exact h.nameLength
      | 3, _ => exact h.dataLength
      | 4, _ => exact h.attributes
    · have := h.name j (by simpa using hj)
      simp only [List.length_cons, List.length_nil, pack, List.getElem_map, List.getElem_range]
      rw [← this]; congr 1; omega
    · have := h.data j (by simpa using hj)
      simp only [List.length_cons, List.length_nil, pack_length]
      simp only [pack, List.getElem_map, List.getElem_range]
      rw [← this]; congr 1; omega

/-! ## Loads and stores -/

/-- How many words there are for variables. -/
def room (w : UInt64) : Nat := w.toNat - 32

theorem last_eq (m : Mem w) : (w - 32).toNat = room w := by
  have := m.room; have := w.toNat_lt
  simp only [room, UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega

theorem place_eq {i : UInt64} (h : i.toNat < room w) : (32 + i).toNat = 32 + i.toNat := by
  have := w.toNat_lt
  unfold room at h
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega

theorem load_eq {i : UInt64} (h : i.toNat < room w) : load m i = m.read (32 + i.toNat) := by
  unfold load
  rw [dite_eq_left (by rw [UInt64.lt_iff_toNat_lt, last_eq m]; exact h), Mem.get_eq, place_eq h]

theorem store_read {i v : UInt64} (h : i.toNat < room w) (j : Nat) :
    (store m i v).read j = if j = 32 + i.toNat then v else m.read j := by
  unfold store
  rw [dite_eq_left (by rw [UInt64.lt_iff_toNat_lt, last_eq m]; exact h), Mem.read_set, place_eq h]

@[simp] theorem store_rounds {i v : UInt64} : (store m i v).rounds = m.rounds := by
  unfold store; split <;> rfl

theorem sum_eq {b0 b1 b2 b3 b4 b5 b6 b7 : UInt64} {f : Nat → Nat} (lt : ∀ k, f k < 256)
    (h0 : b0.toNat = f 0) (h1 : b1.toNat = f 1) (h2 : b2.toNat = f 2) (h3 : b3.toNat = f 3)
    (h4 : b4.toNat = f 4) (h5 : b5.toNat = f 5) (h6 : b6.toNat = f 6) (h7 : b7.toNat = f 7) :
    b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296 + b5 * 1099511627776 +
      b6 * 281474976710656 + b7 * 72057594037927936 = .ofNat (digits f) := by
  rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (digits_lt lt)]
  have l0 := lt 0; have l1 := lt 1; have l2 := lt 2; have l3 := lt 3
  have l4 := lt 4; have l5 := lt 5; have l6 := lt 6; have l7 := lt 7
  unfold digits
  simp only [UInt64.toNat_add, UInt64.toNat_mul, h0, h1, h2, h3, h4, h5, h6, h7, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  generalize f 0 = x0 at *; generalize f 1 = x1 at *; generalize f 2 = x2 at *
  generalize f 3 = x3 at *; generalize f 4 = x4 at *; generalize f 5 = x5 at *
  generalize f 6 = x6 at *; generalize f 7 = x7 at *
  clear h0 h1 h2 h3 h4 h5 h6 h7
  omega

theorem gather_eq {byte : UInt64 → UInt64} {i : UInt64} {f : Nat → Nat} (hi : i.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, i.toNat ≤ x.toNat → x.toNat < i.toNat + 8 → (byte x).toNat = f (x.toNat - i.toNat))
    (lt : ∀ k, f k < 256) : gather byte i = .ofNat (digits f) := by
  have a : ∀ c : UInt64, c.toNat < 8 → (i + c).toNat = i.toNat + c.toNat := fun c hc => by
    rw [UInt64.toNat_add]; omega
  have g : ∀ c : UInt64, c.toNat < 8 → (byte (i + c)).toNat = f c.toNat := fun c hc => by
    rw [h _ (by rw [a c hc]; omega) (by rw [a c hc]; omega), a c hc]; congr 1; omega
  have g0 := h i (by omega) (by omega)
  rw [Nat.sub_self] at g0
  exact sum_eq lt g0 (g 1 (by decide)) (g 2 (by decide)) (g 3 (by decide)) (g 4 (by decide))
    (g 5 (by decide)) (g 6 (by decide)) (g 7 (by decide))

/-- The bytes of an input. -/
noncomputable def bytesOf {n : UInt64} (t : Input n) : List UInt8 := t.bytes.toList

@[simp] theorem bytesOf_length {n : UInt64} (t : Input n) : (bytesOf t).length = n.toNat := by
  simp [bytesOf, t.sized]

theorem at_byte {n : UInt64} (t : Input n) (i : UInt64) : (t.at i).toNat = byteAt (bytesOf t) i.toNat := by
  rw [at_eq]
  simp [byteAt, bytesOf, Input.view, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem eight_eq {n : UInt64} (t : Input n) {j : UInt64} (h : 8 * j.toNat + 8 ≤ 2 ^ 64) :
    eight t (8 * j) = packed (bytesOf t) j.toNat := by
  have e : (8 * j).toNat = 8 * j.toNat := by
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  refine gather_eq (by omega) (fun x h1 h2 => ?_) fun k => byteAt_lt _ _
  rw [at_byte]; congr 1; omega

theorem wordsOf_eq {x : UInt64} (h : x.toNat + 7 < 2 ^ 64) :
    (wordsOf x).toNat = wordsFor x.toNat := by
  unfold wordsOf wordsFor
  simp only [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

end LeanBoot.Core.Variables

/-!
# Variables: what a search does
-/

namespace LeanBoot.Core.Variables

open LeanBoot.Spec.Variables
open Mem (word put)

variable {n d w : UInt64} {m m' : Mem w}

/-! ## Numbers -/

theorem plus {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem less {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  have := a.toNat_lt; have := b.toNat_lt
  rw [UInt64.toNat_sub]; omega

theorem room_lt (w : UInt64) : room w < 2 ^ 64 := by
  have := w.toNat_lt; unfold room; omega

theorem ofNat_nat {x : Nat} (h : x < 2 ^ 64) : (UInt64.ofNat x).toNat = x := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem load_at {p c : UInt64} (h : p.toNat + c.toNat < room w) :
    load m (p + c) = m.read (32 + (p.toNat + c.toNat)) := by
  have := room_lt w
  have e := plus (a := p) (b := c) (by omega)
  rw [load_eq (by rw [e]; exact h), e]

/-! ## What the words hold -/

/-- The words hold these variables, and there is memory for them. -/
structure In (m : Mem w) (l : List Entry) : Prop where
  /-- Word 2 says how many words they take. -/
  used : (m.read 2).toNat = total l
  /-- They are there. -/
  holds : Holds m 0 (encodeAll l)
  /-- They fit. -/
  fits : total l ≤ room w

theorem In.same {l : List Entry} (h : In m l) (two : m'.read 2 = m.read 2)
    (e : ∀ j, 32 ≤ j → m'.read j = m.read j) : In m' l :=
  ⟨by rw [two, h.used], h.holds.same fun j _ _ => e _ (by omega), h.fits⟩

/-- A variable is at `p`, inside the memory. -/
structure Var (m : Mem w) (p : UInt64) (e : Entry) : Prop where
  /-- Its words. -/
  fields : Fields m p.toNat e
  /-- They are inside. -/
  inside : p.toNat + e.size ≤ room w

theorem In.var {pre post : List Entry} {e : Entry} (h : In m (pre ++ e :: post)) {p : UInt64}
    (hp : p.toNat = total pre) : Var m p e := by
  have b := h.holds
  rw [encodeAll_append, encodeAll_cons, holds_append, holds_append, encodeAll_length,
    Nat.zero_add] at b
  have f := h.fits
  rw [total_append, total_cons] at f
  exact ⟨by rw [hp]; exact holds_encode.mp b.2.1, by omega⟩

variable {p : UInt64} {e : Entry}

/-- The memory has fewer than 2^56 words. No machine has as many. -/
def Real (w : UInt64) : Prop := w.toNat < 2 ^ 56

theorem Var.name_lt (v : Var m p e) (r : Real w) : e.name.length < 2 ^ 59 := by
  have := v.inside; unfold Real at r; unfold Entry.size wordsFor room at this; omega

theorem Var.data_lt (v : Var m p e) (r : Real w) : e.data.length < 2 ^ 59 := by
  have := v.inside; unfold Real at r; unfold Entry.size wordsFor room at this; omega

theorem Var.first (v : Var m p e) : load m p = e.vendor.1 := by
  have := v.inside; have := size_pos e
  rw [load_eq (by omega), v.fields.first]

theorem Var.second (v : Var m p e) : load m (p + 1) = e.vendor.2 := by
  have := v.inside; have := size_pos e
  rw [load_at (by rw [UInt64.toNat_one]; omega), UInt64.toNat_one, v.fields.second]

theorem Var.nameLength (v : Var m p e) : load m (p + 2) = .ofNat e.name.length := by
  have := v.inside; have := size_pos e
  have c : (2 : UInt64).toNat = 2 := rfl
  rw [load_at (by rw [c]; omega), c, v.fields.nameLength]

theorem Var.dataLength (v : Var m p e) : load m (p + 3) = .ofNat e.data.length := by
  have := v.inside; have := size_pos e
  have c : (3 : UInt64).toNat = 3 := rfl
  rw [load_at (by rw [c]; omega), c, v.fields.dataLength]

theorem Var.attributes (v : Var m p e) : load m (p + 4) = e.attributes := by
  have := v.inside; have := size_pos e
  have c : (4 : UInt64).toNat = 4 := rfl
  rw [load_at (by rw [c]; omega), c, v.fields.attributes]

theorem Var.size (v : Var m p e) (r : Real w) : (sizeAt m p).toNat = e.size := by
  have h1 := v.name_lt r; have h2 := v.data_lt r
  have i := v.inside
  have := room_lt w
  have c : (5 : UInt64).toNat = 5 := rfl
  have n1 : (wordsOf (.ofNat e.name.length)).toNat = wordsFor e.name.length := by
    rw [wordsOf_eq (by rw [ofNat_nat (by omega)]; omega), ofNat_nat (by omega)]
  have n2 : (wordsOf (.ofNat e.data.length)).toNat = wordsFor e.data.length := by
    rw [wordsOf_eq (by rw [ofNat_nat (by omega)]; omega), ofNat_nat (by omega)]
  unfold sizeAt
  unfold Entry.size at i ⊢
  rw [v.nameLength, v.dataLength]
  have s1 := plus (a := 5) (b := wordsOf (.ofNat e.name.length)) (by rw [c, n1]; omega)
  rw [plus (by rw [s1, c, n1, n2]; omega), s1, c, n1, n2]

/-- Whether a variable can be seen, as word 3 says. -/
noncomputable def seen (m : Mem w) (e : Entry) : Bool := m.read 3 == 0 || e.runtime

theorem Var.shows (v : Var m p e) : shows m p = seen m e := by
  unfold Variables.shows seen Entry.runtime
  rw [v.attributes, Mem.word_eq]
  congr 1

theorem Var.same (v : Var m p e) (h : ∀ j, 32 ≤ j → m'.read j = m.read j) : Var m' p e := by
  obtain ⟨⟨a, b, c, d, f, g, i⟩, z⟩ := v
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩, z⟩ <;> rw [h _ (by omega)]
  all_goals first | assumption | exact g j hj | exact i j hj

/-- Two variables in the same place are one. -/
theorem Var.unique {e' : Entry} (r : Real w) (v : Var m p e) (v' : Var m p e') : e = e' := by
  have a := v.name_lt r; have a' := v'.name_lt r
  have b := v.data_lt r; have b' := v'.data_lt r
  have hn : e.name.length = e'.name.length := by
    have := v.nameLength.symm.trans v'.nameLength
    rw [← UInt64.toNat_inj, ofNat_nat (by omega), ofNat_nat (by omega)] at this; exact this
  have hd : e.data.length = e'.data.length := by
    have := v.dataLength.symm.trans v'.dataLength
    rw [← UInt64.toNat_inj, ofNat_nat (by omega), ofNat_nat (by omega)] at this; exact this
  have en : e.name = e'.name := packed_eq hn fun j hj => by
    rw [← v.fields.name j hj, ← v'.fields.name j (hn ▸ hj)]
  have ed : e.data = e'.data := packed_eq hd fun j hj => by
    rw [← v.fields.data j hj, ← v'.fields.data j (hd ▸ hj), hn]
  have e1 := v.first.symm.trans v'.first
  have e2 := v.second.symm.trans v'.second
  have e3 := v.attributes.symm.trans v'.attributes
  cases e; cases e'
  simp only [Entry.mk.injEq]
  exact ⟨Prod.ext e1 e2, en, e3, ed⟩

/-! ## Comparing a name -/

/-- What a comparison leaves. -/
structure Compared (m m' : Mem w) (yes : Bool) (rounds : Nat) : Prop where
  /-- Every word but 5 is as it was. -/
  keeps : ∀ j, j ≠ 5 → m'.read j = m.read j
  /-- Word 5 has the answer. -/
  says : m'.read 5 = if yes then 1 else 0
  /-- The rounds are few. -/
  rounds : m'.rounds ≤ m.rounds + rounds

theorem five_eq : (5 : UInt64).toNat = 5 := rfl

/-- The loop of a comparison. `f` gives the words of the name that is wanted. It stands for any
function here, or Lean's kernel would work out its sums. -/
theorem compare_loop (v : Var m p e) {f : UInt64 → UInt64} {name : List UInt8} {most : UInt64}
    (len : e.name.length = name.length) (wn : most.toNat = wordsFor e.name.length)
    (hf : ∀ x : UInt64, x.toNat < wordsFor e.name.length → f x = packed name x.toNat) :
    Compared m (loop most 0 (put m 5 1) fun j m =>
      if f j = load m (p + 5 + j) then .again (j + 1) m else .stop (put m 5 0))
      (decide (e.name = name)) (wordsFor e.name.length) := by
  have lt := room_lt w
  have i := v.inside
  unfold Entry.size at i
  refine loop_rule (P := fun left x m' => x.toNat + left = wordsFor e.name.length ∧
      (∀ j, j ≠ 5 → m'.read j = m.read j) ∧ m'.read 5 = 1 ∧
      m'.rounds + left = m.rounds + wordsFor e.name.length ∧
      ∀ j < x.toNat, packed e.name j = packed name j)
    (Q := fun m' => Compared m m' _ _) ?_ ?_ ?_
  · rintro left x m' ⟨hx, k, one, rs, same⟩
    have x1 : (x + 1).toNat = x.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
    have e1 : f x = packed name x.toNat := hf x (by omega)
    have p5 : (p + 5).toNat = p.toNat + 5 := plus (by rw [five_eq]; omega)
    have e2 : load m'.tick (p + 5 + x) = packed e.name x.toNat := by
      rw [load_at (by rw [p5]; omega), p5, Mem.read_tick, k _ (by omega),
        v.fields.name _ (by omega)]
    rw [e1, e2]
    by_cases q : packed name x.toNat = packed e.name x.toNat
    · rw [ite_eq_left q]
      refine ⟨by omega, k, one, by rw [Mem.rounds_tick]; omega, fun j hj => ?_⟩
      by_cases h : j = x.toNat
      · rw [h, q]
      · exact same j (by omega)
    · rw [ite_eq_right q]
      refine ⟨fun j hj => ?_, ?_, by rw [Mem.rounds_put, Mem.rounds_tick]; omega⟩
      · rw [Mem.read_put]; exact (ite_eq_right hj).trans (k j hj)
      · rw [Mem.read_put]
        have : ¬ e.name = name := fun h => q (by rw [h])
        simp [this]
  · rintro x m' ⟨hx, k, one, rs, same⟩
    have : e.name = name :=
      packed_eq (len) fun j hj => same j (by omega)
    exact ⟨k, by rw [one]; simp [this], by omega⟩
  · rw [wn]
    refine ⟨Nat.zero_add _, fun j hj => ?_, ?_, by rw [Mem.rounds_put], fun j hj => ?_⟩
    · rw [Mem.read_put]; exact ite_eq_right hj
    · rw [Mem.read_put]; exact ite_eq_left rfl
    · exact absurd hj (Nat.not_lt_zero _)

theorem compare_did (r : Real w) (v : Var m p e) (t : Input n) (a b : UInt64) :
    Compared m (compare t a b p m) (e.is (a, b) (bytesOf t) && seen m e) (wordsFor e.name.length) := by
  have lt := room_lt w
  have i := v.inside
  have ln := v.name_lt r
  unfold compare
  rw [v.first, v.second, v.nameLength, v.shows]
  by_cases c : (e.vendor.1 == a && e.vendor.2 == b && UInt64.ofNat e.name.length == n && seen m e) = true
  · rw [ite_eq_left c]
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
    have len : e.name.length = n.toNat := by rw [← c3, ofNat_nat (by omega)]
    have wn : (wordsOf n).toNat = wordsFor e.name.length := by rw [wordsOf_eq (by omega), len]
    have is_ : (e.is (a, b) (bytesOf t) && seen m e) = decide (e.name = bytesOf t) := by
      rw [c4, Bool.and_true, Entry.is, ← c1, ← c2]; simp
    rw [is_]
    exact compare_loop v (f := fun j => eight t (8 * j)) (by rw [len, bytesOf_length]) wn fun x hx =>
      eight_eq t (by unfold wordsFor at hx; omega)
  · rw [ite_eq_right c]
    have no : (e.is (a, b) (bytesOf t) && seen m e) = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [Bool.and_eq_true, Entry.is, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine c ?_
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨by rw [h1], by rw [h1]⟩, ?_⟩, h3⟩
      rw [h2, bytesOf_length]; simp
    rw [no]
    refine ⟨fun j hj => ?_, ?_, by rw [Mem.rounds_put]; exact Nat.le_add_right _ _⟩
    · rw [Mem.read_put]; exact ite_eq_right hj
    · rw [Mem.read_put]; exact ite_eq_left rfl

/-! ## Searching -/

/-- What a search leaves. It looked at the variables `l`, and `front` are those before. -/
structure Searched (m m' : Mem w) (front l : List Entry) (good : Entry → Bool) : Prop where
  /-- Every word but 1, 4 and 5 is as it was. -/
  keeps : ∀ j, j ≠ 1 → j ≠ 4 → j ≠ 5 → m'.read j = m.read j
  /-- The rounds are few. -/
  rounds : m'.rounds ≤ m.rounds + total l + 1
  /-- Nothing was found, or the first good one. -/
  found : (m'.read 4 = 0 ∧ ∀ e ∈ l, good e = false) ∨
    ∃ pre e post, l = pre ++ e :: post ∧ m'.read 4 = 1 ∧
      (m'.read 1).toNat = total front + total pre ∧ good e = true ∧ ∀ x ∈ pre, good x = false

theorem walk {look : UInt64 → Mem w → Mem w} {yes : UInt64 → Mem w → Prop}
    [∀ p m, Decidable (yes p m)] {good : Entry → Bool} {front l : List Entry} (r : Real w)
    (h : In m (front ++ l)) (hp : p.toNat = total front)
    (did : ∀ (m' : Mem w) p e, (∀ j, j ≠ 1 → j ≠ 4 → j ≠ 5 → m'.read j = m.read j) → Var m' p e →
      (∀ j, j ≠ 5 → (look p m').read j = m'.read j) ∧
        (look p m').rounds ≤ m'.rounds + (e.size - 1) ∧ (yes p (look p m') ↔ good e = true)) :
    Searched m (loop (word m 2) p (put m 4 0) fun p m =>
      if p < word m 2 then
        if yes p (look p m) then .stop (put (put (look p m) 4 1) 1 p)
        else .again (p + sizeAt (look p m) p) (look p m)
      else .stop m) front l good := by
  have lt := room_lt w
  have fits := h.fits
  have used := h.used
  rw [total_append] at fits used
  have two : (2 : UInt64).toNat = 2 := rfl
  refine loop_rule (P := fun left x m' => ∃ pre post, l = pre ++ post ∧
      x.toNat = total front + total pre ∧ (∀ e ∈ pre, good e = false) ∧
      (∀ j, j ≠ 1 → j ≠ 4 → j ≠ 5 → m'.read j = m.read j) ∧ m'.read 4 = 0 ∧
      m'.rounds ≤ m.rounds + total pre ∧ pre.length + left = total front + total l)
    (Q := fun m' => Searched m m' front l good) ?_ ?_ ?_
  · rintro left x m' ⟨pre, post, rfl, hx, no, k, z, rs, len⟩
    have c : x < word m'.tick 2 ↔ x.toNat < total front + total (pre ++ post) := by
      rw [UInt64.lt_iff_toNat_lt, Mem.word_eq, Mem.read_tick, two,
        k 2 (by decide) (by decide) (by decide), used]
    cases post with
    | nil =>
      rw [ite_eq_right (by rw [c]; simp; omega)]
      exact ⟨k, by simp only [Mem.rounds_tick, List.append_nil]; omega,
        .inl ⟨z, by simpa using no⟩⟩
    | cons e post =>
      have pos := size_pos e
      rw [total_append, total_cons] at fits
      rw [ite_eq_left (by rw [c, total_append, total_cons]; omega)]
      have inn : In m'.tick ((front ++ pre) ++ e :: post) := by
        rw [List.append_assoc]
        exact h.same (k 2 (by decide) (by decide) (by decide)) fun j _ =>
          k j (by omega) (by omega) (by omega)
      have v := inn.var (p := x) (by rw [total_append, hx])
      obtain ⟨d1, d2, d3⟩ := did m'.tick x e k v
      have v' : Var (look x m'.tick) x e := v.same fun j _ => d1 j (by omega)
      rw [Mem.rounds_tick] at d2
      by_cases g : good e = true
      · rw [ite_eq_left (d3.mpr g)]
        refine ⟨fun j h1 h4 h5 => ?_, ?_, .inr ⟨pre, e, post, rfl, ?_, ?_, g, no⟩⟩
        · rw [Mem.read_put]
          refine (ite_eq_right h1).trans ?_
          rw [Mem.read_put]
          exact (ite_eq_right h4).trans ((d1 j h5).trans (k j h1 h4 h5))
        · simp only [Mem.rounds_put, total_append, total_cons]; omega
        · simp
        · simp [hx]
      · rw [ite_eq_right fun h => g (d3.mp h)]
        have sz := v'.size r
        refine ⟨pre ++ [e], post, by simp, ?_, ?_, fun j h1 h4 h5 => (d1 j h5).trans (k j h1 h4 h5),
          (d1 4 (by decide)).trans z, ?_, ?_⟩
        · rw [plus (by rw [sz]; omega), sz, hx]; simp; omega
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact no x hx
          · cases List.mem_singleton.mp hx; simpa using g
        · simp only [total_append, total_cons, total_nil]; omega
        · simp only [List.length_append, List.length_singleton]; omega
  · rintro x m' ⟨pre, post, rfl, hx, no, k, z, rs, len⟩
    have a := total_length pre
    rw [total_append] at len
    have : post = [] := by
      cases post with
      | nil => rfl
      | cons e post => have := size_pos e; rw [total_cons] at len; omega
    subst this
    exact ⟨k, by simp only [List.append_nil]; omega, .inl ⟨z, by simpa using no⟩⟩
  · refine ⟨[], l, rfl, by rw [hp]; rfl, by simp, fun j _ h4 _ => ?_, ?_,
      by rw [Mem.rounds_put]; exact Nat.le_add_right _ _, ?_⟩
    · rw [Mem.read_put]; exact ite_eq_right h4
    · rw [Mem.read_put]; exact ite_eq_left rfl
    · rw [Mem.word_eq, two, used]; simp

theorem seen_same (k : m'.read 3 = m.read 3) : seen m' = seen m := by
  funext e; unfold seen; rw [k]

theorem seek_did {l : List Entry} (r : Real w) (h : In m l) (t : Input n) (a b : UInt64) :
    Searched m (seek t a b m) [] l fun e => e.is (a, b) (bytesOf t) && seen m e := by
  refine walk (look := compare t a b) (yes := fun _ m => word m 5 = 1) (p := 0) r (by simpa using h)
    rfl fun m' p e k v => ?_
  have c := compare_did r v t a b
  refine ⟨c.keeps, Nat.le_trans c.rounds (by unfold Entry.size; omega), ?_⟩
  rw [Mem.word_eq, five_eq, c.says, seen_same (k 3 (by decide) (by decide) (by decide))]
  split
  next h => simp [h]
  next h => simp [h]

theorem skip_did {front l : List Entry} (r : Real w) (h : In m (front ++ l))
    (hp : p.toNat = total front) : Searched m (skip p m) front l (seen m) := by
  refine walk (look := fun _ m => m) (yes := fun p m => shows m p = true) r h hp fun m' p e k v => ?_
  refine ⟨fun _ _ => rfl, Nat.le_add_right _ _, ?_⟩
  rw [v.shows, seen_same (k 3 (by decide) (by decide) (by decide))]

theorem Searched.in {front l l' : List Entry} {good : Entry → Bool} (s : Searched m m' front l good)
    (h : In m l') : In m' l' :=
  h.same (s.keeps 2 (by decide) (by decide) (by decide)) fun j _ => s.keeps j (by omega) (by omega) (by omega)

end LeanBoot.Core.Variables

/-!
# Variables: what writing one does
-/

namespace LeanBoot.Core.Variables

open LeanBoot.Spec.Variables
open Mem (word put)

variable {n d w : UInt64} {m m' : Mem w} {p : UInt64} {e : Entry}

/-- What writing `c` words at `q` leaves. -/
structure Wrote (m m' : Mem w) (q c : Nat) (value : Nat → UInt64) : Prop where
  /-- They are there. -/
  new : ∀ j < c, m'.read (32 + q + j) = value j
  /-- Everything else is as it was. -/
  keeps : ∀ j, j < 32 + q ∨ 32 + q + c ≤ j → m'.read j = m.read j
  /-- One round for each. -/
  rounds : m'.rounds = m.rounds + c

theorem fill {to most : UInt64} {make : UInt64 → Mem w → UInt64} {value : Nat → UInt64} {q c : Nat}
    (hq : to.toNat = q) (hc : most.toNat = c) (fits : q + c ≤ room w)
    (did : ∀ (j : UInt64) (m' : Mem w), j.toNat < c → (∀ i < 32 + q, m'.read i = m.read i) →
      make j m' = value j.toNat) :
    Wrote m (loop most 0 m fun j m => .again (j + 1) (store m (to + j) (make j m))) q c value := by
  have lt := room_lt w
  refine loop_rule (P := fun left x m' => x.toNat + left = c ∧
      (∀ j < x.toNat, m'.read (32 + q + j) = value j) ∧
      (∀ j, j < 32 + q ∨ 32 + q + x.toNat ≤ j → m'.read j = m.read j) ∧
      m'.rounds = m.rounds + x.toNat) (Q := fun m' => Wrote m m' q c value) ?_ ?_ ?_
  · rintro left x m' ⟨hx, new, k, rs⟩
    have x1 : (x + 1).toNat = x.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
    have tx : (to + x).toNat = q + x.toNat := by rw [plus (by omega), hq]
    have xr : (to + x).toNat < room w := by omega
    refine ⟨by omega, fun j hj => ?_, fun j hj => ?_, by rw [store_rounds, Mem.rounds_tick, rs, x1]; omega⟩
    · rw [store_read xr, tx]
      by_cases e : j = x.toNat
      · rw [ite_eq_left (by omega), e]
        exact did x m'.tick (by omega) fun i hi => k i (.inl hi)
      · rw [ite_eq_right (by omega)]; exact new j (by omega)
    · rw [store_read xr, tx, ite_eq_right (by omega)]; exact k j (by omega)
  · rintro x m' ⟨hx, new, k, rs⟩
    have : x.toNat = c := by omega
    exact ⟨this ▸ new, this ▸ k, this ▸ rs⟩
  · exact ⟨by simp [hc], by simp, fun _ _ => rfl, by simp⟩

theorem putName_did (t : Input n) {to : UInt64} (hn : n.toNat + 7 < 2 ^ 64)
    (fits : to.toNat + wordsFor n.toNat ≤ room w) :
    Wrote m (putName t to m) to.toNat (wordsFor n.toNat) (packed (bytesOf t)) :=
  fill (make := fun j _ => eight t (8 * j)) rfl (wordsOf_eq hn) fits fun j _ hj _ =>
    eight_eq t (by unfold wordsFor at hj; omega)

/-- Bytes that are in the words from `q` on. -/
def Bytes (m : Mem w) (q : Nat) (l : List UInt8) : Prop :=
  ∀ j < wordsFor l.length, m.read (32 + (q + j)) = packed l j

theorem byteAt_append (a b : List UInt8) (i : Nat) :
    byteAt (a ++ b) i = if i < a.length then byteAt a i else byteAt b (i - a.length) := by
  unfold byteAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

theorem joined_eq {u : Input d} {from_ old : UInt64} {l : List UInt8} (hl : old.toNat = l.length)
    (has : Bytes m from_.toNat l) (fits : l = [] ∨ from_.toNat + wordsFor l.length ≤ room w)
    (i : UInt64) : (joined u m from_ old i).toNat = byteAt (l ++ bytesOf u) i.toNat := by
  have lt := room_lt w
  have i8 : (i / 8).toNat = i.toNat / 8 := by
    simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  unfold joined
  rw [byteAt_append, ← hl]
  by_cases c : i < old
  · have c' := UInt64.lt_iff_toNat_lt.mp c
    rw [ite_eq_left c, ite_eq_left c', ← byteOf_packed]
    have ne : l ≠ [] := by rintro rfl; simp at hl; omega
    have f := fits.resolve_left ne
    have q : i.toNat / 8 < wordsFor l.length := by unfold wordsFor; omega
    rw [load_at (by omega), i8, has _ q]
    unfold byteOf
    generalize packed l (i.toNat / 8) = x
    have s : (i % 8 * 8).toNat = i.toNat % 8 * 8 := by
      simp only [UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    simp only [UInt64.toNat_mod, UInt64.toNat_shiftRight, s, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (a := i.toNat % 8 * 8) (by omega)]
  · have c' : ¬ i.toNat < old.toNat := fun h => c (UInt64.lt_iff_toNat_lt.mpr h)
    rw [ite_eq_right c, ite_eq_right c', at_byte, less (by omega)]

theorem putData_did (u : Input d) {from_ old whole to : UInt64} {l : List UInt8}
    (hl : old.toNat = l.length) (hw : whole.toNat = l.length + d.toNat) (lw : whole.toNat + 7 < 2 ^ 64)
    (has : Bytes m from_.toNat l) (before : l = [] ∨ from_.toNat + wordsFor l.length ≤ to.toNat)
    (fits : to.toNat + wordsFor whole.toNat ≤ room w) :
    Wrote m (putData u from_ old whole to m) to.toNat (wordsFor whole.toNat)
      (packed (l ++ bytesOf u)) := by
  refine fill (make := fun j m => gather (fun i => joined u m from_ old i) (8 * j)) rfl
    (wordsOf_eq lw) fits fun j m' hj k => ?_
  have e : (8 * j).toNat = 8 * j.toNat := by
    unfold wordsFor at hj
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  refine gather_eq (by unfold wordsFor at hj; omega) (fun x h1 h2 => ?_) fun k => byteAt_lt _ _
  rw [joined_eq hl (fun j hj => ?_) (before.imp_right fun _ => by omega)]
  · congr 1; omega
  · have : l ≠ [] := by rintro rfl; simp [wordsFor] at hj
    rw [k _ (by have := before.resolve_left this; omega)]; exact has j hj

/-- Writing after the last variable. `l'` is the data that is there and goes in front of the new. -/
theorem add_did {l : List Entry} {l' : List UInt8} (h : In m l) (t : Input n) (u : Input d)
    {a b attributes from_ old : UInt64} (hl : old.toNat = l'.length)
    (has : Bytes m from_.toNat l') (before : l' = [] ∨ from_.toNat + wordsFor l'.length ≤ total l)
    (hn : n.toNat < 2 ^ 63) (hd : d.toNat < 2 ^ 63) (ho : l'.length < 2 ^ 60)
    (fits : total l + (⟨(a, b), bytesOf t, attributes, l' ++ bytesOf u⟩ : Entry).size ≤ room w) :
    In (add t u a b attributes from_ old m) (l ++ [⟨(a, b), bytesOf t, attributes, l' ++ bytesOf u⟩]) ∧
      (∀ j < 32, j ≠ 2 → (add t u a b attributes from_ old m).read j = m.read j) ∧
      (add t u a b attributes from_ old m).rounds =
        m.rounds + wordsFor n.toNat + wordsFor (l'.length + d.toNat) := by
  have lt := room_lt w
  have two : (2 : UInt64).toNat = 2 := rfl
  have three : (3 : UInt64).toNat = 3 := rfl
  have four : (4 : UInt64).toNat = 4 := rfl
  have fits' := fits
  simp only [Entry.size, bytesOf_length, List.length_append] at fits'
  have hp : (word m 2).toNat = total l := by rw [Mem.word_eq, two, h.used]
  have whole : (old + d).toNat = l'.length + d.toNat := by rw [plus (by omega), hl]
  have wn : (wordsOf n).toNat = wordsFor n.toNat := wordsOf_eq (by omega)
  have ww : (wordsOf (old + d)).toNat = wordsFor (l'.length + d.toNat) := by
    rw [wordsOf_eq (by omega), whole]
  unfold add
  dsimp only
  generalize word m 2 = p at hp
  have p1 : (p + 1).toNat = p.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
  have p2 : (p + 2).toNat = p.toNat + 2 := plus (by rw [two]; omega)
  have p3 : (p + 3).toNat = p.toNat + 3 := plus (by rw [three]; omega)
  have p4 : (p + 4).toNat = p.toNat + 4 := plus (by rw [four]; omega)
  have p5 : (p + 5).toNat = p.toNat + 5 := plus (by rw [five_eq]; omega)
  have pn : (p + 5 + wordsOf n).toNat = p.toNat + 5 + wordsFor n.toNat := by
    rw [plus (by omega), p5, wn]
  have pe : (p + 5 + wordsOf n + wordsOf (old + d)).toNat =
      p.toNat + 5 + wordsFor n.toNat + wordsFor (l'.length + d.toNat) := by
    rw [plus (by omega), pn, ww]
  have s1 : ∀ j, (store (store (store (store (store m p a) (p + 1) b) (p + 2) n) (p + 3) (old + d))
      (p + 4) attributes).read j = if j = 32 + p.toNat + 4 then attributes
        else if j = 32 + p.toNat + 3 then old + d else if j = 32 + p.toNat + 2 then n
        else if j = 32 + p.toNat + 1 then b else if j = 32 + p.toNat then a else m.read j := fun j => by
    rw [store_read (by omega), store_read (by omega), store_read (by omega), store_read (by omega),
      store_read (by omega), p1, p2, p3, p4]
    simp only [Nat.add_assoc]
  have r1 : (store (store (store (store (store m p a) (p + 1) b) (p + 2) n) (p + 3) (old + d))
      (p + 4) attributes).rounds = m.rounds := by simp
  generalize store (store (store (store (store m p a) (p + 1) b) (p + 2) n) (p + 3) (old + d))
      (p + 4) attributes = m1 at s1 r1
  have n1 := putName_did (m := m1) t (to := p + 5) (by omega) (by omega)
  generalize putName t (p + 5) m1 = m2 at n1
  have low2 : ∀ j < 32 + p.toNat, m2.read j = m.read j := fun j hj => by
    rw [n1.keeps j (.inl (by omega)), s1]
    repeat rw [ite_eq_right (by omega)]
  have d1 := putData_did (m := m2) u (from_ := from_) (to := p + 5 + wordsOf n) hl whole (by omega)
    (fun j hj => by
      have : l' ≠ [] := by rintro rfl; simp [wordsFor] at hj
      rw [low2 _ (by have := before.resolve_left this; omega)]; exact has j hj)
    (before.imp_right fun _ => by omega) (by rw [whole]; omega)
  generalize putData u from_ old (old + d) (p + 5 + wordsOf n) m2 = m3 at d1
  have low3 : ∀ j < 32 + p.toNat, m3.read j = m.read j := fun j hj => by
    rw [d1.keeps j (.inl (by omega)), low2 j hj]
  have mid : ∀ j < 5, m3.read (32 + (p.toNat + j)) = m1.read (32 + (p.toNat + j)) := fun j hj => by
    rw [d1.keeps _ (.inl (by omega)), n1.keeps _ (.inl (by omega))]
  refine ⟨⟨?_, ?_, by simpa using fits⟩, fun j hj h2 => ?_, ?_⟩
  · simp only [Mem.read_put, two, ite_true, pe, total_append, total_cons, total_nil, Entry.size,
      bytesOf_length, List.length_append]
    omega
  · rw [encodeAll_append, holds_append, encodeAll_length, Nat.zero_add]
    constructor
    · refine h.holds.same fun j _ hj => ?_
      rw [Mem.read_put]
      exact (ite_eq_right (by rw [two]; omega)).trans (low3 _ (by simp at hj; omega))
    · rw [encodeAll_cons, show encodeAll [] = [] from rfl, List.append_nil, holds_encode, ← hp]
      have up : ∀ j v, m3.read (32 + j) = v → (put m3 2 (p + 5 + wordsOf n + wordsOf (old + d))).read
          (32 + j) = v := fun j v h => by
        rw [Mem.read_put]; exact (ite_eq_right (by rw [two]; omega)).trans h
      refine ⟨up _ _ ?_, up _ _ ?_, up _ _ ?_, up _ _ ?_, up _ _ ?_, fun j hj => up _ _ ?_,
        fun j hj => up _ _ ?_⟩
      · refine (mid 0 (by omega)).trans ?_
        rw [s1]; repeat rw [ite_eq_right (by omega)]
        exact ite_eq_left (by omega)
      · refine (mid 1 (by omega)).trans ?_
        rw [s1]; repeat rw [ite_eq_right (by omega)]
        exact ite_eq_left (by omega)
      · refine (mid 2 (by omega)).trans ?_
        rw [s1]; repeat rw [ite_eq_right (by omega)]
        rw [ite_eq_left (by omega)]; simp
      · refine (mid 3 (by omega)).trans ?_
        rw [s1, ite_eq_right (by omega), ite_eq_left (by omega), ← UInt64.toNat_inj, whole,
          ofNat_nat (by simp; omega)]; simp
      · refine (mid 4 (by omega)).trans ?_
        rw [s1, ite_eq_left (by omega)]
      · simp only [bytesOf_length] at hj
        rw [d1.keeps _ (.inl (by omega)), ← n1.new j hj, p5]
        congr 1; omega
      · simp only [bytesOf_length, List.length_append] at hj ⊢
        rw [← d1.new j (by rw [whole]; exact hj), pn]
        congr 1; omega
  · rw [Mem.read_put]; exact (ite_eq_right h2).trans (low3 j (by omega))
  · rw [Mem.rounds_put, d1.rounds, n1.rounds, r1, whole]

end LeanBoot.Core.Variables

/-!
# Variables: what every call leaves true
-/

namespace LeanBoot.Spec.Variables

open LeanBoot.Variables

variable {room : Nat} {s : State}

/-- A name of a variable: whose it is, and its bytes. -/
abbrev Name := Id × List UInt8

/-- The name of a variable. -/
def Entry.key (e : Entry) : Name := (e.vendor, e.name)

/-- What every state that calls lead to has. -/
structure Good (room : Nat) (s : State) : Prop where
  /-- The variables fit. -/
  fits : total s.entries ≤ capacity room
  /-- No two have the same name. -/
  once : (s.entries.map Entry.key).Nodup

theorem is_iff {e : Entry} {v : Id} {n : List UInt8} : e.is v n = true ↔ e.key = (v, n) := by
  simp [Entry.is, Entry.key]

/-- The variables without the one of this name. -/
def others (s : State) (v : Id) (n : List UInt8) : List Entry := s.entries.filter fun e => !e.is v n

theorem mem_others {v : Id} {n : List UInt8} {e : Entry} :
    e ∈ others s v n ↔ e ∈ s.entries ∧ e.key ≠ (v, n) := by
  simp only [others, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, is_iff, ne_eq]

theorem others_once (g : Good room s) (v : Id) (n : List UInt8) :
    ((others s v n).map Entry.key).Nodup :=
  g.once.sublist (List.filter_sublist.map _)

theorem total_filter (l : List Entry) (p : Entry → Bool) : total (l.filter p) ≤ total l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    simp only [total, List.filter_cons] at *
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

theorem place_changes (room : Nat) (s : State) (more : Bool) (new : Entry) :
    (place room s more new).1 = s ∧ ((place room s more new).2 = .done → more = true ∧ new.data = []) ∨
    (place room s more new).2 = .done ∧
      (removes more new = true ∧ (place room s more new).1 = ⟨others s new.vendor new.name, s.ended⟩ ∨
        removes more new = false ∧
        (∀ e, s.entries.find? (·.is new.vendor new.name) = some e → e.attributes = new.attributes) ∧
        ∃ whole : Entry, whole = { new with data :=
              (if more then ((s.entries.find? (·.is new.vendor new.name)).map (·.data)).getD [] else []) ++
                new.data } ∧
          total (others s new.vendor new.name) + whole.size ≤ capacity room ∧
          (place room s more new).1 = ⟨others s new.vendor new.name ++ [whole], s.ended⟩) := by
  unfold place
  dsimp only
  split
  next c =>
    split
    next => exact .inr ⟨rfl, .inl ⟨c, rfl⟩⟩
    next => exact .inl ⟨rfl, nofun⟩
  next c =>
    have c : removes more new = false := by simpa using c
    split
    next c' =>
      exact .inl ⟨rfl, fun _ => ⟨by unfold removes at c; cases more <;> simp_all, c'⟩⟩
    next =>
      split
      next => exact .inl ⟨rfl, nofun⟩
      next a =>
        generalize (if more = true then
          (Option.map (fun x => x.data) (List.find? (fun x => x.is new.vendor new.name) s.entries)).getD []
          else []) = before
        split
        next => exact .inl ⟨rfl, nofun⟩
        next f =>
          rw [not_or] at f
          refine .inr ⟨rfl, .inr ⟨c, fun e he => ?_, _, rfl, Nat.le_of_not_lt f.2, rfl⟩⟩
          rw [he] at a; simpa using a

/-- What an accepted write leaves: nothing of this name, or the new variable at the end. -/
theorem write_changes (room : Nat) (s : State) (more : Bool) (new : Entry) :
    (write room s more new).1 = s ∧ ((write room s more new).2 = .done → more = true ∧ new.data = []) ∨
    s.forbids more new = false ∧ (write room s more new).2 = .done ∧
      (removes more new = true ∧ (write room s more new).1 = ⟨others s new.vendor new.name, s.ended⟩ ∨
        removes more new = false ∧
        (∀ e, s.entries.find? (·.is new.vendor new.name) = some e → e.attributes = new.attributes) ∧
        ∃ whole : Entry, whole = { new with data :=
              (if more then ((s.entries.find? (·.is new.vendor new.name)).map (·.data)).getD [] else []) ++
                new.data } ∧
          total (others s new.vendor new.name) + whole.size ≤ capacity room ∧
          (write room s more new).1 = ⟨others s new.vendor new.name ++ [whole], s.ended⟩) := by
  unfold write
  cases h : s.forbids more new with
  | true => exact .inl ⟨rfl, nofun⟩
  | false => exact (place_changes room s more new).imp_right fun q => ⟨rfl, q⟩

theorem write_good (g : Good room s) (more : Bool) (new : Entry) : Good room (write room s more new).1 := by
  rcases write_changes room s more new with ⟨e, -⟩ | ⟨-, -, ⟨-, e⟩ | ⟨-, -, whole, w, f, e⟩⟩
  · rw [e]; exact g
  · rw [e]
    exact ⟨Nat.le_trans (total_filter _ _) g.fits, others_once g _ _⟩
  · rw [e]
    refine ⟨by simpa [total] using f, ?_⟩
    dsimp only
    rw [List.map_append, List.nodup_append]
    refine ⟨others_once g _ _, by simp, fun a ha b hb e => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    exact (mem_others.mp hx).2 (e.trans (hb.trans (by rw [w]; rfl)))

/-! ## As a machine -/

theorem fresh_good (room : Nat) : Good room fresh := ⟨by simp [fresh, total], by simp [fresh]⟩

end LeanBoot.Spec.Variables

/-!
# Variables: what taking one away does
-/

namespace LeanBoot.Core.Variables

open LeanBoot.Spec.Variables
open Mem (word put)

variable {n d w : UInt64} {m m' : Mem w} {p : UInt64} {e : Entry}

theorem shut_did {pre post : List Entry} (r : Real w) (h : In m (pre ++ e :: post))
    (hp : p.toNat = total pre) : In (shut p m) (pre ++ post) ∧
      (∀ j < 32, j ≠ 2 → (shut p m).read j = m.read j) ∧
      (shut p m).rounds ≤ m.rounds + total post := by
  have lt := room_lt w
  have v := h.var hp
  have sz := v.size r
  have fits := h.fits
  have used := h.used
  rw [total_append, total_cons] at fits used
  have two : (2 : UInt64).toNat = 2 := rfl
  unfold shut
  dsimp only
  generalize sizeAt m p = size at sz
  have left_ : (word m 2 - size).toNat = total pre + total post := by
    rw [less (by rw [Mem.word_eq, two, used, sz]; omega), Mem.word_eq, two, used, sz]; omega
  generalize word m 2 - size = left at left_
  have most : (left - p).toNat = total post := by rw [less (by omega)]; omega
  suffices q : ∀ m', m' = (loop (left - p) p m fun x m =>
      .again (x + 1) (store m x (load m (x + size)))) →
      (∀ j < 32 + total pre, m'.read j = m.read j) ∧ m'.rounds ≤ m.rounds + total post ∧
      ∀ j < total post, m'.read (32 + total pre + j) = m.read (32 + (total pre + e.size) + j) by
    obtain ⟨q1, q2, q3⟩ := q _ rfl
    generalize (loop (left - p) p m fun x m =>
      .again (x + 1) (store m x (load m (x + size)))) = m' at q1 q2 q3
    have b := h.holds
    rw [encodeAll_append, encodeAll_cons, holds_append, holds_append, encodeAll_length,
      encode_length, Nat.zero_add] at b
    refine ⟨⟨by simp [left_], ?_, by simp; omega⟩, fun j hj h2 => ?_, by simpa using q2⟩
    · rw [encodeAll_append, holds_append, encodeAll_length, Nat.zero_add]
      refine ⟨b.1.same fun j _ hj => ?_, fun j hj => ?_⟩
      · rw [Mem.read_put]
        exact (ite_eq_right (by rw [two]; omega)).trans (q1 _ (by simp at hj; omega))
      · rw [Mem.read_put]
        refine (ite_eq_right (by rw [two]; omega)).trans ?_
        rw [q3 j (by simpa using hj)]; exact b.2.2 j hj
    · rw [Mem.read_put]
      exact (ite_eq_right h2).trans (q1 j (by omega))
  rintro _ rfl
  refine loop_rule (P := fun left x m' => x.toNat + left = total pre + total post ∧
      total pre ≤ x.toNat ∧ (∀ j < 32 + total pre, m'.read j = m.read j) ∧
      m'.rounds + left ≤ m.rounds + total post ∧
      ∀ j, m'.read (32 + total pre + j) =
        if total pre + j < x.toNat then m.read (32 + (total pre + e.size) + j)
        else m.read (32 + total pre + j))
    (Q := fun m' => (∀ j < 32 + total pre, m'.read j = m.read j) ∧ m'.rounds ≤ m.rounds + total post ∧
      ∀ j < total post, m'.read (32 + total pre + j) = m.read (32 + (total pre + e.size) + j)) ?_ ?_ ?_
  · rintro left x m' ⟨hx, le, k, rs, q⟩
    have x1 : (x + 1).toNat = x.toNat + 1 := plus (by rw [UInt64.toNat_one]; omega)
    have xr : x.toNat < room w := by omega
    refine ⟨by omega, by omega, fun j hj => ?_, by rw [store_rounds, Mem.rounds_tick]; omega,
      fun j => ?_⟩
    · rw [store_read xr, ite_eq_right (by omega)]; exact k j hj
    · rw [store_read xr]
      by_cases c : total pre + j = x.toNat
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), load_at (by omega), Mem.read_tick, sz]
        have := q (j + e.size)
        rw [ite_eq_right (by omega)] at this
        rw [show 32 + (x.toNat + e.size) = 32 + total pre + (j + e.size) by omega, this]
        congr 1; omega
      · rw [ite_eq_right (by omega), Mem.read_tick, q j]
        by_cases c' : total pre + j < x.toNat
        · rw [ite_eq_left c', ite_eq_left (by omega)]
        · rw [ite_eq_right c', ite_eq_right (by omega)]
  · rintro x m' ⟨hx, le, k, rs, q⟩
    exact ⟨k, by omega, fun j hj => by rw [q j, ite_eq_left (by omega)]⟩
  · rw [most]
    exact ⟨by omega, by omega, fun _ _ => rfl, by omega, fun j => by rw [ite_eq_right (by omega)]⟩

end LeanBoot.Core.Variables

/-!
# Variables: the linked calls

Each linked call beside its specification. The words are the
firmware's own. So an input of the core is a whole life: what the words held at first, the calls so
far, and one more, with any numbers.
-/

namespace LeanBoot.Core.Variables

open LeanBoot.Spec.Variables
open Mem (word put)

variable {n d w : UInt64} {m m' : Mem w} {p : UInt64} {e : Entry}

/-! ## Reading the words -/

/-- The words hold this state. -/
structure At (m : Mem w) (s : State) : Prop where
  /-- The variables. -/
  entries : In m s.entries
  /-- Word 3 says whether boot services have ended. -/
  ended : m.read 3 = if s.ended then 1 else 0

theorem in_unique (r : Real w) : ∀ {l l' : List Entry}, In m l → In m l' → l = l' := by
  suffices h : ∀ (l l' front : List Entry), In m (front ++ l) → In m (front ++ l') → l = l' from
    fun {l l'} a b => h l l' [] a b
  intro l
  induction l with
  | nil =>
    intro l' front a b
    have := a.used.symm.trans b.used
    cases l' with
    | nil => rfl
    | cons e l' =>
      have := size_pos e
      simp only [List.append_nil, total_append, total_cons] at *; omega
  | cons e l ih =>
    intro l' front a b
    have same := a.used.symm.trans b.used
    cases l' with
    | nil =>
      have := size_pos e
      simp only [List.append_nil, total_append, total_cons] at *; omega
    | cons e' l' =>
      have lt := room_lt w
      have f := a.fits
      rw [total_append] at f
      have hp : (UInt64.ofNat (total front)).toNat = total front := ofNat_nat (by omega)
      have := (a.var hp).unique r (b.var hp)
      subst this
      rw [ih l' (front ++ [e]) (by simpa using a) (by simpa using b)]

theorem at_unique (r : Real w) {s s' : State} (h : At m s) (h' : At m s') : s = s' := by
  obtain ⟨l, x⟩ := s; obtain ⟨l', x'⟩ := s'
  have a := in_unique r h.entries h'.entries
  have b := h.ended.symm.trans h'.ended
  dsimp only at a b
  subst a
  cases x <;> cases x' <;> first | rfl | (simp at b)

open Classical in
/-- The state that the words hold. There is one at most (`at_unique`). -/
noncomputable def state (m : Mem w) : State := if h : ∃ s, At m s then h.choose else fresh

open Classical in
/-- The variable at `p`. There is one at most (`Var.unique`). -/
noncomputable def entry (m : Mem w) (p : UInt64) : Option Entry :=
  if h : ∃ e, Var m p e then some h.choose else none

theorem At.state_eq (r : Real w) {s : State} (h : At m s) : state m = s := by
  have x : ∃ s, At m s := ⟨s, h⟩
  unfold state
  rw [dite_eq_left x]
  exact at_unique r x.choose_spec h

theorem Var.entry_eq (r : Real w) (v : Var m p e) : entry m p = some e := by
  have x : ∃ e, Var m p e := ⟨e, v⟩
  unfold entry
  rw [dite_eq_left x, x.choose_spec.unique r v]

/-! ## The calls -/

/-- What the status in word 0 says. -/
noncomputable def answer (m : Mem w) : Answer :=
  if m.read 0 = 0 then .done
  else if m.read 0 = 1 then .missing
  else if m.read 0 = 2 then .different
  else if m.read 0 = 3 then .full
  else .ended

/-- The most rounds of one call. -/
def callRounds (w : UInt64) : Nat := 4 * room w + 3

theorem At.seen {s : State} (h : At m s) : seen m = s.shows := by
  funext e
  unfold Variables.seen State.shows
  rw [h.ended]
  cases s.ended <;> simp

theorem At.put {s : State} (h : At m s) {i v : UInt64} (c : i.toNat < 32) (n2 : i.toNat ≠ 2)
    (n3 : i.toNat ≠ 3) : At (Mem.put m i v c) s := by
  refine ⟨h.entries.same ?_ fun j hj => ?_, ?_⟩
  · rw [Mem.read_put]; exact ite_eq_right (Ne.symm n2)
  · rw [Mem.read_put]; exact ite_eq_right (by omega)
  · rw [Mem.read_put]; exact (ite_eq_right (Ne.symm n3)).trans h.ended

theorem Searched.at {front l : List Entry} {good : Entry → Bool} (f : Searched m m' front l good)
    {s : State} (h : At m s) : At m' s :=
  ⟨f.in h.entries, (f.keeps 3 (by decide) (by decide) (by decide)).trans h.ended⟩

/-- What a write leaves. -/
structure Did (m m' : Mem w) (after : State × Answer) : Prop where
  /-- The state. -/
  state : At m' after.1
  /-- The answer. -/
  answer : answer m' = after.2
  /-- The rounds are few. -/
  rounds : m'.rounds ≤ m.rounds + callRounds w

theorem answer_put (v : UInt64) : answer (put m 0 v) = if v = 0 then .done else if v = 1 then .missing
    else if v = 2 then .different else if v = 3 then .full else .ended := by
  unfold answer
  have : (put m 0 v).read 0 = v := by rw [Mem.read_put]; exact ite_eq_left rfl
  rw [this]

theorem others_eq {pre post : List Entry} (once : ((pre ++ e :: post).map Entry.key).Nodup) {v : Id}
    {name : List UInt8} (k : e.is v name = true) :
    (pre ++ e :: post).filter (fun e => !e.is v name) = pre ++ post := by
  have key := is_iff.mp k
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at once
  have a : ∀ x ∈ pre, (!x.is v name) = true := fun x hx => by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, is_iff]
    exact fun h => once.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self ..) (h.trans key.symm)
  have b : ∀ x ∈ post, (!x.is v name) = true := fun x hx => by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, is_iff]
    exact fun h => once.2.1.1 (key.trans h.symm ▸ List.mem_map_of_mem hx)
  rw [List.filter_append, List.filter_cons, k, List.filter_eq_self.mpr a, List.filter_eq_self.mpr b]
  simp

theorem find_eq {pre post : List Entry} {q : Entry → Bool} (k : q e = true)
    (no : ∀ x ∈ pre, q x = false) : (pre ++ e :: post).find? q = some e := by
  rw [List.find?_append, List.find?_eq_none.mpr (fun x hx => by rw [no x hx]; simp), List.find?_cons, k]
  rfl

/-- The part of a write that makes the new variable. -/
theorem change_did (r : Real w) {l : List Entry} (h : At m ⟨l, false⟩)
    (once : (l.map Entry.key).Nodup) (cap : total l ≤ capacity (room w))
    (t : Input n) (u : Input d) {a b attributes more found p : UInt64}
    (fnd : found = 0 ∧ (∀ e ∈ l, e.is (a, b) (bytesOf t) = false) ∨
      ∃ pre e post, l = pre ++ e :: post ∧ found = 1 ∧ p.toNat = total pre ∧
        e.is (a, b) (bytesOf t) = true ∧ ∀ x ∈ pre, x.is (a, b) (bytesOf t) = false)
    (whole : Entry) (hw : whole = ⟨(a, b), bytesOf t, attributes,
      (if more = 1 then ((l.find? (·.is (a, b) (bytesOf t))).map (·.data)).getD [] else []) ++
        bytesOf u⟩) :
    ∃ m', change t u a b attributes more found p m = m' ∧
      m'.rounds ≤ m.rounds + 2 * room w ∧
      if largest (room w) < whole.size ∨
          capacity (room w) < total (l.filter fun e => !e.is (a, b) (bytesOf t)) + whole.size then
        At m' ⟨l, false⟩ ∧ answer m' = .full
      else At m' ⟨(l.filter fun e => !e.is (a, b) (bytesOf t)) ++ [whole], false⟩ ∧
        answer m' = .done := by
  have r' : w.toNat < 2 ^ 56 := r
  have two : (2 : UInt64).toNat = 2 := rfl
  have three : (3 : UInt64).toNat = 3 := rfl
  have hr : (w - 32).toNat = room w := last_eq m
  have hl : (share w).toNat = largest (room w) := by
    unfold share largest
    simp only [UInt64.toNat_div, hr, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have lr : largest (room w) ≤ room w := by unfold largest; omega
  have rw_ : room w < 2 ^ 56 := by unfold room; omega
  have hu : (word m 2).toNat = total l := by rw [Mem.word_eq, two]; exact h.entries.used
  -- what is there already
  obtain ⟨old, was, l', hold, hwas, hfrom, hlen, hdata, hrest⟩ : ∃ (old was : UInt64) (l' : List UInt8),
      (if found = 1 ∧ more = 1 then load m (p + 3) else 0) = old ∧
      (if found = 1 then sizeAt m p else 0) = was ∧
      (Bytes m (p + 5 + wordsOf n).toNat l' ∧
        (l' = [] ∨ (p + 5 + wordsOf n).toNat + wordsFor l'.length ≤ total l)) ∧
      (old.toNat = l'.length ∧ l'.length < 2 ^ 59) ∧
      l' = (if more = 1 then ((l.find? (·.is (a, b) (bytesOf t))).map (·.data)).getD [] else []) ∧
      total (l.filter fun e => !e.is (a, b) (bytesOf t)) + was.toNat = total l := by
    rcases fnd with ⟨rfl, no⟩ | ⟨pre, e, post, rfl, rfl, hp, k, no⟩
    · refine ⟨0, 0, [], ite_eq_right (by simp), ite_eq_right (by simp),
        ⟨fun j hj => by simp [wordsFor] at hj, .inl rfl⟩, ⟨rfl, by simp⟩, ?_, ?_⟩
      · rw [List.find?_eq_none.mpr fun x hx => by rw [no x hx]; simp]; simp
      · rw [List.filter_eq_self.mpr fun x hx => by rw [no x hx]; rfl]; rfl
    · have v := h.entries.var hp
      have fits := h.entries.fits
      have key := is_iff.mp k
      have nm : e.name = bytesOf t := congrArg Prod.snd key
      have sz := v.size r
      have i := v.inside
      have dl := v.data_lt r
      have nl : e.name.length = n.toNat := by rw [nm, bytesOf_length]
      have sz' : e.size = 5 + wordsFor n.toNat + wordsFor e.data.length := by rw [← nl]; rfl
      have wn : (wordsOf n).toNat = wordsFor n.toNat := wordsOf_eq (by unfold wordsFor at sz'; omega)
      have p5 : (p + 5).toNat = p.toNat + 5 := plus (by rw [five_eq]; omega)
      have pn : (p + 5 + wordsOf n).toNat = p.toNat + 5 + wordsFor n.toNat := by
        rw [plus (by omega), p5, wn]
      have tot : total (pre ++ post) + (sizeAt m p).toNat = total (pre ++ e :: post) := by
        rw [sz, total_append, total_append, total_cons]; omega
      rw [others_eq once k, find_eq k no]
      by_cases c : more = 1
      · refine ⟨_, _, e.data, ite_eq_left ⟨rfl, c⟩, ite_eq_left rfl, ⟨fun j hj => ?_, .inr ?_⟩,
          ⟨by rw [v.dataLength, ofNat_nat (by omega)], dl⟩, by rw [ite_eq_left c]; rfl, tot⟩
        · rw [pn, ← nl]; exact v.fields.data j hj
        · rw [pn, total_append, total_cons]; omega
      · exact ⟨_, _, [], ite_eq_right fun h => c h.2, ite_eq_left rfl,
          ⟨fun j hj => by simp [wordsFor] at hj, .inl rfl⟩, ⟨rfl, by simp⟩,
          by rw [ite_eq_right c], tot⟩
  refine ⟨_, rfl, ?_⟩
  unfold change
  rw [hold, hwas]
  dsimp only
  rw [← hdata] at hw
  have ws : whole.size = 5 + wordsFor n.toNat + wordsFor (l'.length + d.toNat) := by
    rw [hw]; simp [Entry.size]
  have refused : (put m 0 3).rounds ≤ m.rounds + 2 * room w ∧
      At (put m 0 3) ⟨l, false⟩ ∧ answer (put m 0 3) = .full :=
    ⟨by rw [Mem.rounds_put]; exact Nat.le_add_right _ _, h.put (by decide) (by decide) (by decide),
      by rw [answer_put]; rfl⟩
  have hn8 : (n / 8).toNat = n.toNat / 8 := by
    simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have hd8 : (d / 8).toNat = d.toNat / 8 := by
    simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  by_cases c1 : w < n / 8 ∨ w < d / 8
  · rw [ite_eq_left c1]
    rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, hn8, hd8] at c1
    refine ⟨refused.1, ?_⟩
    rw [ite_eq_left (.inl (by unfold room wordsFor at *; omega))]
    exact refused.2
  · rw [ite_eq_right c1]
    rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, hn8, hd8, not_or] at c1
    have wn : (wordsOf n).toNat = wordsFor n.toNat := wordsOf_eq (by omega)
    have od : (old + d).toNat = l'.length + d.toNat := by rw [plus (by omega), hlen.1]
    have wd : (wordsOf (old + d)).toNat = wordsFor (l'.length + d.toNat) := by
      rw [wordsOf_eq (by omega), od]
    have wl1 : wordsFor n.toNat ≤ 2 ^ 58 := by unfold wordsFor; omega
    have wl2 : wordsFor (l'.length + d.toNat) ≤ 2 ^ 58 := by unfold wordsFor; omega
    have size_ : (5 + wordsOf n + wordsOf (old + d)).toNat = whole.size := by
      have : (5 + wordsOf n).toNat = 5 + wordsFor n.toNat := by
        rw [plus (by rw [five_eq]; omega), five_eq, wn]
      rw [plus (by omega), this, wd, ws]
    have capE : (w - 32 - share w).toNat = capacity (room w) := by
      rw [less (by omega), hr, hl]; rfl
    have capr : capacity (room w) + largest (room w) = room w := by unfold capacity; omega
    have tl : total l ≤ room w := h.entries.fits
    have left_ : (word m 2 - was + (5 + wordsOf n + wordsOf (old + d))).toNat =
        total (l.filter fun e => !e.is (a, b) (bytesOf t)) + whole.size := by
      have : (word m 2 - was).toNat = total (l.filter fun e => !e.is (a, b) (bytesOf t)) := by
        rw [less (by omega)]; omega
      rw [plus (by omega), this, size_]
    have same : (share w < 5 + wordsOf n + wordsOf (old + d) ∨
        w - 32 - share w < word m 2 - was + (5 + wordsOf n + wordsOf (old + d))) ↔
        (largest (room w) < whole.size ∨ capacity (room w) <
          total (l.filter fun e => !e.is (a, b) (bytesOf t)) + whole.size) := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, size_, hl, capE, left_]
    by_cases c2 : largest (room w) < whole.size ∨ capacity (room w) <
        total (l.filter fun e => !e.is (a, b) (bytesOf t)) + whole.size
    · rw [ite_eq_left (same.mpr c2), ite_eq_left c2]
      exact refused
    · rw [ite_eq_right fun h => c2 (same.mp h), ite_eq_right c2]
      rw [not_or] at c2
      obtain ⟨a1, a2, a3⟩ := add_did (l := l) h.entries t u (a := a) (b := b) (attributes := attributes) hlen.1
        hfrom.1 hfrom.2 (by omega) (by omega) (by omega) (by rw [← hw]; omega)
      rw [← hw] at a1
      generalize add t u a b attributes (p + 5 + wordsOf n) old m = m1 at a1 a2 a3
      have e3 : m1.read 3 = 0 := (a2 3 (by decide) (by decide)).trans h.ended
      rcases fnd with ⟨rfl, no⟩ | ⟨pre, e, post, rfl, rfl, hp, k, no⟩
      · rw [ite_eq_right (show ¬ (0 : UInt64) = 1 by decide),
          List.filter_eq_self.mpr fun x hx => by rw [no x hx]; rfl]
        have at1 : At m1 ⟨l ++ [whole], false⟩ := ⟨a1, e3⟩
        exact ⟨by rw [Mem.rounds_put]; omega, at1.put (by decide) (by decide) (by decide),
          by rw [answer_put]; rfl⟩
      · rw [ite_eq_left rfl, others_eq once k]
        rw [List.append_assoc, List.cons_append] at a1
        obtain ⟨s1, s2, s3⟩ := shut_did r a1 hp
        have at1 : At (shut p m1) ⟨pre ++ post ++ [whole], false⟩ :=
          ⟨by simpa using s1, (s2 3 (by decide) (by decide)).trans e3⟩
        refine ⟨?_, at1.put (by decide) (by decide) (by decide), by rw [answer_put]; rfl⟩
        rw [Mem.rounds_put]
        rw [others_eq once k, total_append] at c2
        rw [total_append, total_cons, total_nil] at s3
        omega

theorem place_did (r : Real w) {s : State} (h : At m s) (g : Good (room w) s) (en : s.ended = false)
    (t : Input n) (u : Input d) (a b attributes : UInt64) (more : Bool) :
    At (place t u a b attributes (if more then 1 else 0) m)
        (Spec.Variables.place (room w) s more ⟨(a, b), bytesOf t, attributes, bytesOf u⟩).1 ∧
      answer (place t u a b attributes (if more then 1 else 0) m) =
        (Spec.Variables.place (room w) s more ⟨(a, b), bytesOf t, attributes, bytesOf u⟩).2 ∧
      (place t u a b attributes (if more then 1 else 0) m).rounds ≤ m.rounds + (3 * room w + 2) := by
  have fits := h.entries.fits
  unfold place Spec.Variables.place removes
  dsimp only
  simp only [decide_eq_true_eq, en]
  have f := seek_did r h.entries t a b
  have good : (fun e : Entry => e.is (a, b) (bytesOf t) && seen m e) = (·.is (a, b) (bytesOf t)) := by
    funext e; rw [h.seen]; simp [State.shows, en]
  rw [good] at f
  have h1 := f.at h
  have rs := f.rounds
  have fnd := f.found
  generalize seek t a b m = m1 at f h1 rs fnd
  have dn : d = 0 ↔ bytesOf u = [] := by
    rw [← List.length_eq_zero_iff, bytesOf_length, ← UInt64.toNat_inj]; rfl
  have at4 : attributes / 2 % 4 = 0 ↔ attributes.toNat / 2 % 4 = 0 := by
    rw [← UInt64.toNat_inj]
    simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have mz : (if more = true then (1 : UInt64) else 0) = 0 ↔ (!more) = true := by cases more <;> simp
  have m1' : (if more = true then (1 : UInt64) else 0) = 1 ↔ more = true := by cases more <;> simp
  have w4 : word m1 4 = m1.read 4 := Mem.word_eq ..
  have w1 : word m1 1 = m1.read 1 := Mem.word_eq ..
  rw [w4, w1]
  have h1' : At m1 ⟨s.entries, false⟩ := ⟨h1.entries, by rw [h1.ended, en]⟩
  have back : s = ⟨s.entries, false⟩ := by rw [← en]
  simp only [mz, dn, at4]
  by_cases c1 : (!more) = true ∧ (bytesOf u = [] ∨ attributes.toNat / 2 % 4 = 0)
  · rw [ite_eq_left c1, ite_eq_left c1]
    rcases fnd with ⟨z, no⟩ | ⟨pre, e, post, l, z, hp, k, no⟩
    · rw [ite_eq_right (by rw [z]; decide),
        List.find?_eq_none.mpr fun x hx => by rw [no x hx]; simp, ite_eq_right (by simp)]
      exact ⟨h1.put (by decide) (by decide) (by decide), by rw [answer_put]; rfl,
        by rw [Mem.rounds_put]; omega⟩
    · have once := g.once
      have used := h1'.entries
      rw [l] at used once fits rs ⊢
      rw [ite_eq_left z, find_eq k no, ite_eq_left (c := (some e).isSome = true) rfl, others_eq once k]
      obtain ⟨s1, s2, s3⟩ := shut_did r used (by simpa using hp)
      have at1 : At (shut (m1.read 1) m1) ⟨pre ++ post, false⟩ :=
        ⟨s1, (s2 3 (by decide) (by decide)).trans h1'.ended⟩
      refine ⟨at1.put (by decide) (by decide) (by decide), by rw [answer_put]; rfl, ?_⟩
      rw [Mem.rounds_put]
      rw [total_append, total_cons] at fits rs
      omega
  rw [ite_eq_right c1, ite_eq_right c1]
  by_cases c2 : bytesOf u = []
  · rw [ite_eq_left c2, ite_eq_left c2]
    exact ⟨h1.put (by decide) (by decide) (by decide), by rw [answer_put]; rfl,
      by rw [Mem.rounds_put]; omega⟩
  rw [ite_eq_right c2, ite_eq_right c2]
  have same : (m1.read 4 = 1 ∧ load m1 (m1.read 1 + 4) ≠ attributes) ↔
      ((s.entries.find? (·.is (a, b) (bytesOf t))).any (·.attributes ≠ attributes)) = true := by
    rcases fnd with ⟨z, no⟩ | ⟨pre, e, post, l, z, hp, k, no⟩
    · rw [z, List.find?_eq_none.mpr fun x hx => by rw [no x hx]; simp]; simp
    · have used := h1'.entries
      rw [l] at used
      rw [l, find_eq k no, (used.var (by simpa using hp)).attributes]; simp [z]
  by_cases c3 : m1.read 4 = 1 ∧ load m1 (m1.read 1 + 4) ≠ attributes
  · rw [ite_eq_left c3, ite_eq_left (same.mp c3)]
    exact ⟨h1.put (by decide) (by decide) (by decide), by rw [answer_put]; rfl,
      by rw [Mem.rounds_put]; omega⟩
  rw [ite_eq_right c3, ite_eq_right fun h => c3 (same.mpr h)]
  obtain ⟨m2, e2, r2, q⟩ := change_did r h1' g.once g.fits t u (a := a) (b := b)
    (attributes := attributes) (more := if more = true then 1 else 0) (found := m1.read 4)
    (p := m1.read 1) (fnd.imp_right fun ⟨pre, e, post, l, z, hp, k, no⟩ =>
      ⟨pre, e, post, l, z, by simpa using hp, k, no⟩) _ rfl
  rw [e2]
  simp only [m1'] at q
  generalize hw : (⟨(a, b), bytesOf t, attributes, (if more = true then
    ((s.entries.find? (·.is (a, b) (bytesOf t))).map (·.data)).getD [] else []) ++ bytesOf u⟩ : Entry) =
      whole at q ⊢
  by_cases c : largest (room w) < whole.size ∨ capacity (room w) <
      total (s.entries.filter fun e => !e.is (a, b) (bytesOf t)) + whole.size
  · rw [ite_eq_left c] at q ⊢
    exact ⟨back ▸ q.1, q.2, by omega⟩
  · rw [ite_eq_right c] at q ⊢
    exact ⟨q.1, q.2, by omega⟩

theorem place_ended (room : Nat) (l : List Entry) (ended : Bool) (more : Bool) (new : Entry) :
    Spec.Variables.place room ⟨l, ended⟩ more new =
      (⟨(Spec.Variables.place room ⟨l, false⟩ more new).1.entries, ended⟩,
        (Spec.Variables.place room ⟨l, false⟩ more new).2) := by
  unfold Spec.Variables.place
  dsimp only
  repeat' split
  all_goals rfl

/-- Word 3 says again whether boot services have ended. -/
theorem At.again {l : List Entry} {b : Bool} (h : At m ⟨l, b⟩) (ended : Bool) {v : UInt64}
    (hv : v = if ended then 1 else 0) : At (Mem.put m 3 v) ⟨l, ended⟩ := by
  have three : (3 : UInt64).toNat = 3 := rfl
  refine ⟨h.entries.same ?_ fun j hj => ?_, ?_⟩ <;> rw [Mem.read_put, three]
  · exact ite_eq_right (by decide)
  · exact ite_eq_right (by omega)
  · exact (ite_eq_left rfl).trans hv

theorem set_did (r : Real w) {s : State} (h : At m s) (g : Good (room w) s) (t : Input n) (u : Input d)
    (a b attributes : UInt64) (more : Bool) :
    Did m (set t u a b attributes (if more then 1 else 0) m)
      (write (room w) s more ⟨(a, b), bytesOf t, attributes, bytesOf u⟩) := by
  have three : (3 : UInt64).toNat = 3 := rfl
  have cr : callRounds w = 4 * room w + 3 := rfl
  unfold set write
  dsimp only
  obtain ⟨l, en⟩ := s
  cases en with
  | false =>
    have e3 : word m 3 = 0 := (Mem.word_eq ..).trans h.ended
    rw [e3, ite_eq_left (c := (0 : UInt64) = 0) rfl,
      ite_eq_right (c := State.forbids _ _ _ = true) (by simp [State.forbids])]
    have q := place_did r h g rfl t u a b attributes more
    exact ⟨q.1, q.2.1, by omega⟩
  | true =>
    have e3 : word m 3 = 1 := (Mem.word_eq ..).trans h.ended
    rw [e3, ite_eq_right (c := (1 : UInt64) = 0) (by decide)]
    have h0 : At (put m 3 0) ⟨l, false⟩ := h.again false rfl
    have g0 : Good (room w) ⟨l, false⟩ := ⟨g.fits, g.once⟩
    have f := seek_did r h0.entries t a b
    have good : (fun e : Entry => e.is (a, b) (bytesOf t) && seen (put m 3 0) e) =
        (·.is (a, b) (bytesOf t)) := by
      funext e; rw [h0.seen]; simp [State.shows]
    rw [good] at f
    have h1 := f.at h0
    have rs := f.rounds
    have fnd := f.found
    rw [Mem.rounds_put] at rs
    have fits := h0.entries.fits
    dsimp only at fits fnd rs
    generalize seek t a b (put m 3 0) = m1 at f h1 rs fnd
    have w4 : word m1 4 = m1.read 4 := Mem.word_eq ..
    have w1 : word m1 1 = m1.read 1 := Mem.word_eq ..
    rw [w4, w1]
    have dn : d = 0 ↔ bytesOf u = [] := by
      rw [← List.length_eq_zero_iff, bytesOf_length, ← UInt64.toNat_inj]; rfl
    have at4 : attributes / 2 % 4 = 0 ↔ attributes.toNat / 2 % 4 = 0 := by
      rw [← UInt64.toNat_inj]
      simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have mz : (if more = true then (1 : UInt64) else 0) = 0 ↔ (!more) = true := by cases more <;> simp
    have old : (m1.read 4 = 1 ∧ load m1 (m1.read 1 + 4) ≠ 7) ↔
        ((l.find? (·.is (a, b) (bytesOf t))).any (!·.lasting)) = true := by
      rcases fnd with ⟨z, no⟩ | ⟨pre, e, post, l', z, hp, k, no⟩
      · rw [z, List.find?_eq_none.mpr fun x hx => by rw [no x hx]; simp]; simp
      · have used := h1.entries
        dsimp only at used
        rw [l'] at used
        rw [l', find_eq k no, (used.var (by simpa using hp)).attributes]; simp [z, Entry.lasting]
    have same : ((m1.read 4 = 1 ∧ load m1 (m1.read 1 + 4) ≠ 7) ∨
        ¬ ((if more = true then (1 : UInt64) else 0) = 0 ∧ (d = 0 ∨ attributes / 2 % 4 = 0)) ∧
          attributes ≠ 7) ↔
        State.forbids ⟨l, true⟩ more ⟨(a, b), bytesOf t, attributes, bytesOf u⟩ = true := by
      rw [old, mz, dn, at4]
      cases more <;> simp [State.forbids, removes, Entry.lasting]
    by_cases c : State.forbids ⟨l, true⟩ more ⟨(a, b), bytesOf t, attributes, bytesOf u⟩ = true
    · rw [ite_eq_left (same.mpr c), ite_eq_left c]
      exact ⟨(h1.again true rfl).put (by decide) (by decide) (by decide), by rw [answer_put]; rfl,
        by rw [Mem.rounds_put, Mem.rounds_put]; omega⟩
    · rw [ite_eq_right fun x => c (same.mp x), ite_eq_right c, place_ended]
      have q := place_did r h1 g0 rfl t u a b attributes more
      refine ⟨At.again q.1 true rfl, ?_, by rw [Mem.rounds_put]; omega⟩
      rw [← q.2.1]
      have zero : ∀ (m : Mem w) (v : UInt64), (put m 3 v).read 0 = m.read 0 := fun m v => by
        rw [Mem.read_put]; exact ite_eq_right (by decide)
      simp only [answer, zero]

/-- What the caller reads after `lean_boot_variables_find`. -/
noncomputable def found (m : Mem w) : Option Entry := if m.read 0 = 0 then entry m (m.read 1) else none

/-- What the caller reads after `lean_boot_variables_next`. -/
noncomputable def following (m : Mem w) : Option (Option Entry) :=
  if m.read 0 = 0 then some (if m.read 4 = 1 then entry m (m.read 1) else none) else none

theorem find_did (r : Real w) {s : State} (h : At m s) (t : Input n) (a b : UInt64) :
    At (find t a b m) s ∧ found (find t a b m) = s.find (a, b) (bytesOf t) ∧
      (find t a b m).rounds ≤ m.rounds + callRounds w := by
  have f := seek_did r h.entries t a b
  rw [h.seen] at f
  have h1 := f.at h
  have rs := f.rounds
  have fnd := f.found
  have fits := h.entries.fits
  unfold find
  dsimp only
  generalize seek t a b m = m1 at f h1 rs fnd
  have h2 : ∀ v, At (put m1 0 v) s := fun v => h1.put (by decide) (by decide) (by decide)
  have w4 : word m1 4 = m1.read 4 := Mem.word_eq ..
  refine ⟨h2 _, ?_, by rw [Mem.rounds_put]; unfold callRounds; omega⟩
  rw [w4]
  unfold found State.find
  have z0 : ∀ v, (put m1 0 v).read 0 = v := fun v => by rw [Mem.read_put]; exact ite_eq_left rfl
  have z1 : ∀ v, (put m1 0 v).read 1 = m1.read 1 := fun v => by
    rw [Mem.read_put]; exact ite_eq_right (by decide)
  rw [z0, z1]
  rcases fnd with ⟨z, no⟩ | ⟨pre, e, post, l, z, hp, k, no⟩
  · rw [z, ite_eq_right (by decide),
      List.find?_eq_none.mpr fun x hx => by rw [no x hx]; simp]
  · rw [z, ite_eq_left rfl, ite_eq_left rfl]
    have used := (h2 0).entries
    rw [l] at used ⊢
    rw [(used.var (by simpa using hp)).entry_eq r]
    exact (find_eq (q := fun e => e.is (a, b) (bytesOf t) && s.shows e) k no).symm

theorem next_did (r : Real w) {s : State} (h : At m s) (t : Input n) (a b : UInt64) :
    At (next t a b m) s ∧ following (next t a b m) = s.next (a, b) (bytesOf t) ∧
      (next t a b m).rounds ≤ m.rounds + callRounds w := by
  have lt := room_lt w
  have fits := h.entries.fits
  have hz : ∀ (m1 : Mem w) (v : UInt64), (put m1 0 v).read 0 = v := fun m1 v => by
    rw [Mem.read_put]; exact ite_eq_left rfl
  have ho : ∀ (m1 : Mem w) (v : UInt64) (j : Nat), j ≠ 0 → (put m1 0 v).read j = m1.read j :=
    fun m1 v j hj => by rw [Mem.read_put]; exact ite_eq_right hj
  -- the first one after `front`
  have after : ∀ (m1 : Mem w) (front l : List Entry) (p : UInt64), At m1 s → s.entries = front ++ l →
      p.toNat = total front → At (put (skip p m1) 0 0) s ∧
        following (put (skip p m1) 0 0) = some (l.find? s.shows) ∧
        (put (skip p m1) 0 0).rounds ≤ m1.rounds + total l + 1 := by
    intro m1 front l p h1 e hp
    have f := skip_did r (e ▸ h1.entries) hp
    rw [h1.seen] at f
    have h2 := f.at h1
    have rs := f.rounds
    have fnd := f.found
    generalize skip p m1 = m2 at f h2 rs fnd
    have h3 : At (put m2 0 0) s := h2.put (by decide) (by decide) (by decide)
    refine ⟨h3, ?_, by rw [Mem.rounds_put]; exact rs⟩
    unfold following
    rw [hz, ite_eq_left rfl, ho _ _ _ (by decide), ho _ _ _ (by decide)]
    rcases fnd with ⟨z, no⟩ | ⟨pre, x, post, l', z, hp, k, no⟩
    · rw [z, ite_eq_right (by decide), List.find?_eq_none.mpr fun x hx => by rw [no x hx]; simp]
    · have used := h3.entries
      rw [e, l', ← List.append_assoc] at used
      rw [z, ite_eq_left rfl, l', find_eq k no,
        (used.var (by rw [hp, total_append])).entry_eq r]
  have n0 : n = 0 ↔ bytesOf t = [] := by
    rw [← List.length_eq_zero_iff, bytesOf_length, ← UInt64.toNat_inj]; rfl
  unfold next State.next
  by_cases c : n = 0
  · rw [ite_eq_left c, ite_eq_left (n0.mp c)]
    obtain ⟨q1, q2, q3⟩ := after m [] s.entries 0 h rfl rfl
    exact ⟨q1, q2, by unfold callRounds; omega⟩
  · rw [ite_eq_right c, ite_eq_right fun h => c (n0.mpr h)]
    have f := seek_did r h.entries t a b
    rw [h.seen] at f
    have h1 := f.at h
    have rs := f.rounds
    have fnd := f.found
    dsimp only
    generalize seek t a b m = m1 at f h1 rs fnd
    have w4 : word m1 4 = m1.read 4 := Mem.word_eq ..
    have w1 : word m1 1 = m1.read 1 := Mem.word_eq ..
    rw [w4, w1]
    rcases fnd with ⟨z, no⟩ | ⟨pre, e, post, l, z, hp, k, no⟩
    · rw [ite_eq_right (by rw [z]; decide), List.findIdx?_eq_none_iff.mpr no]
      refine ⟨h1.put (by decide) (by decide) (by decide), ?_,
        by rw [Mem.rounds_put]; unfold callRounds; omega⟩
      unfold following
      rw [hz, ite_eq_right (by decide)]
    · have used := h1.entries
      rw [l] at used
      have hp : (m1.read 1).toNat = total pre := by simpa using hp
      have v := used.var hp
      have sz := v.size r
      have i := v.inside
      have at_ : s.entries.findIdx? (fun e => e.is (a, b) (bytesOf t) && s.shows e) = some pre.length := by
        rw [List.findIdx?_eq_some_iff_getElem]
        refine ⟨by rw [l]; simp, ?_, fun j hj => ?_⟩
        · simp only [l]; rw [List.getElem_append_right (Nat.le_refl _)]; simpa using k
        · simp only [l]; rw [List.getElem_append_left hj, no _ (List.getElem_mem hj)]; simp
      rw [ite_eq_left z, at_]
      obtain ⟨q1, q2, q3⟩ := after m1 (pre ++ [e]) post (m1.read 1 + sizeAt m1 (m1.read 1)) h1
        (by rw [l]; simp) (by rw [plus (by omega), sz, hp]; simp)
      rw [l, total_append, total_cons] at fits rs
      refine ⟨q1, ?_, by unfold callRounds; omega⟩
      rw [q2]
      simp [l]

theorem close_did {s : State} (h : At m s) : At (close w m) s.close ∧ (close w m).rounds = m.rounds := by
  refine ⟨⟨h.entries.same ?_ fun j hj => ?_, ?_⟩, rfl⟩ <;> unfold close <;> rw [Mem.read_put]
  · exact ite_eq_right (by decide)
  · exact ite_eq_right (by rw [show (3 : UInt64).toNat = 3 from rfl]; omega)
  · exact ite_eq_left rfl

theorem start_did (m : Mem w) : At (start w m) fresh ∧ (start w m).rounds = m.rounds := by
  refine ⟨⟨⟨?_, fun j hj => absurd hj (by simp [fresh, encodeAll]), Nat.zero_le _⟩, ?_⟩, rfl⟩
  · simp [start, fresh]
  · simp [start, fresh]

/-! ## Beside the specification -/

/-- A call in words and bytes. -/
inductive Ask where
  /-- `lean_boot_variables_set`. Its last number is 1 for `more`, and otherwise 0. -/
  | set {n d : UInt64} (name : Input n) (data : Input d) (a b attributes : UInt64) (more : Bool)
  /-- `lean_boot_variables_find`. -/
  | find {n : UInt64} (name : Input n) (a b : UInt64)
  /-- `lean_boot_variables_next`. -/
  | next {n : UInt64} (name : Input n) (a b : UInt64)
  /-- `lean_boot_variables_close`. -/
  | close

/-- What a call answers. -/
inductive Reply where
  /-- How a write ended. -/
  | wrote (answer : Answer)
  /-- The variable that was found. -/
  | found (entry : Option Entry)
  /-- The one after a name, if there is one with this name. -/
  | next (entry : Option (Option Entry))
  /-- Boot services have ended. -/
  | closed

/-- The linked call. -/
def Ask.run (m : Mem w) : Ask → Mem w
  | .set (n := n) (d := d) t u a b attributes more =>
    setCall n d w a b attributes (if more then 1 else 0) t u m
  | .find (n := n) t a b => findCall n w a b t m
  | .next (n := n) t a b => nextCall n w a b t m
  | .close => Variables.close w m

/-- How the caller reads the answer. -/
noncomputable def Ask.reads (m : Mem w) : Ask → Reply
  | .set .. => .wrote (answer m)
  | .find .. => .found (found m)
  | .next .. => .next (following m)
  | .close => .closed

/-- What the specification says. -/
noncomputable def Ask.leads (room : Nat) (s : State) : Ask → State × Reply
  | .set t u a b attributes more =>
    let r := write room s more ⟨(a, b), bytesOf t, attributes, bytesOf u⟩
    (r.1, .wrote r.2)
  | .find t a b => (s, .found (s.find (a, b) (bytesOf t)))
  | .next t a b => (s, .next (s.next (a, b) (bytesOf t)))
  | .close => (s.close, .closed)

theorem Ask.did (r : Real w) {s : State} (h : At m s) (g : Good (room w) s) (a : Ask) :
    At (a.run m) (a.leads (room w) s).1 ∧ a.reads (a.run m) = (a.leads (room w) s).2 ∧
      (a.run m).rounds ≤ m.rounds + callRounds w ∧ Good (room w) (a.leads (room w) s).1 := by
  cases a with
  | set t u a b attributes more =>
    have q := set_did r h g t u a b attributes more
    exact ⟨q.state, congrArg Reply.wrote q.answer, q.rounds, write_good g _ _⟩
  | find t a b =>
    have q := find_did r h t a b
    exact ⟨q.1, congrArg Reply.found q.2.1, q.2.2, g⟩
  | next t a b =>
    have q := next_did r h t a b
    exact ⟨q.1, congrArg Reply.next q.2.1, q.2.2, g⟩
  | close =>
    have q := close_did h
    exact ⟨q.1, rfl, Nat.le_trans (Nat.le_of_eq q.2) (Nat.le_add_right _ _), ⟨g.fits, g.once⟩⟩

/-- How much memory the firmware keeps for the store. -/
structure Sizes where
  /-- In words. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat
  /-- And no more than a machine can have. -/
  real : Real words

/-- The words before anything was done. -/
def Sizes.mem (c : Sizes) (earlier : Nat → UInt64) : Mem c.words :=
  .holding (Array.ofFn fun i : Fin c.words.toNat => earlier i) (by simp) c.enough

/-- What was done with the words so far. -/
structure Life where
  /-- What they held before. -/
  earlier : Nat → UInt64
  /-- The calls since the store was started. -/
  asked : List Ask

/-- The words after all the calls. -/
def Life.now (l : Life) (c : Sizes) : Mem c.words :=
  l.asked.foldl Ask.run (start c.words (c.mem l.earlier))

/-- The state that they should lead to. -/
noncomputable def Life.leads (l : Life) (room : Nat) : State :=
  l.asked.foldl (fun s a => (a.leads room s).1) fresh

theorem asked_right (r : Real w) (l : List Ask) : ∀ {m : Mem w} {s : State}, At m s → Good (room w) s →
    At (l.foldl Ask.run m) (l.foldl (fun s a => (a.leads (room w) s).1) s) ∧
      Good (room w) (l.foldl (fun s a => (a.leads (room w) s).1) s) := by
  induction l with
  | nil => exact fun h g => ⟨h, g⟩
  | cons a l ih =>
    intro m s h g
    have q := a.did r h g
    exact ih q.1 q.2.2.2

theorem Life.right (l : Life) (c : Sizes) : At (l.now c) (l.leads (room c.words)) ∧
    Good (room c.words) (l.leads (room c.words)) :=
  asked_right c.real _ (start_did _).1 (fresh_good _)

/-- The four linked calls that use the store: one more of them after a whole life. -/
noncomputable def caller : LeanBoot.Core Sizes (Life × Ask) (State × Reply) where
  specification c x := x.2.leads (room c.words) (x.1.leads (room c.words))
  running c x := (state (x.2.run (x.1.now c)), x.2.reads (x.2.run (x.1.now c)))
  rounds c x := (x.2.run (x.1.now c)).rounds - (x.1.now c).rounds
  budget c := callRounds c.words

/-- The linked call `lean_boot_variables_start`. It has no loop. -/
noncomputable def starter : LeanBoot.Core Sizes (Nat → UInt64) State where
  specification _ _ := fresh
  running c earlier := state (start c.words (c.mem earlier))
  rounds c earlier := (start c.words (c.mem earlier)).rounds
  budget _ := 0

theorem caller_kept : caller.Promise where
  equal c x := by
    have l := x.1.right c
    have q := x.2.did c.real l.1 l.2
    exact Prod.ext (q.1.state_eq c.real) q.2.1
  bounded c x := by
    have l := x.1.right c
    have := (x.2.did c.real l.1 l.2).2.2.1
    simp only [caller]; omega

theorem starter_kept : starter.Promise where
  equal c _ := (start_did _).1.state_eq c.real
  bounded _ _ := Nat.le_of_eq ((start_did _).2.trans (Mem.rounds_holding ..))

end LeanBoot.Core.Variables

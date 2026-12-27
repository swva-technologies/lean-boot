-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Variables
import LeanBoot.Spec.Variables
import LeanBoot.Memory.Refinement
import LeanBoot.Text.Refinement

/-!
# Variables: what their words hold

Bytes as words and back, and a variable as a list of words. Then what one load and one store of the
running code does to such a list.
-/

namespace LeanBoot.Core.Variables

open LeanBoot.Spec.Variables

/-! ## Bytes and words -/

/-- Eight digits of base 256 as a number. -/
def digits (f : Nat → Nat) : Nat :=
  f 0 + f 1 * 256 + f 2 * 65536 + f 3 * 16777216 + f 4 * 4294967296 + f 5 * 1099511627776 +
    f 6 * 281474976710656 + f 7 * 72057594037927936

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

/-- Byte `i` of a list, or 0 after its end. -/
def byteAt (l : List UInt8) (i : Nat) : Nat := (l.getD i 0).toNat

theorem byteAt_lt (l : List UInt8) (i : Nat) : byteAt l i < 256 := (l.getD i 0).toNat_lt

/-- Word `j` of some bytes. -/
def packed (l : List UInt8) (j : Nat) : UInt64 := .ofNat (digits fun k => byteAt l (8 * j + k))

/-- Some bytes as words. -/
def pack (l : List UInt8) : List UInt64 := (List.range (wordsFor l.length)).map (packed l)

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

/-- A variable as words. -/
def encode (e : Entry) : List UInt64 :=
  [e.vendor.1, e.vendor.2, .ofNat e.name.length, .ofNat e.data.length, e.attributes] ++
    (pack e.name ++ pack e.data)

@[simp] theorem encode_length (e : Entry) : (encode e).length = e.size := by
  simp [encode, Entry.size]; omega

/-- All variables as words. -/
def encodeAll (l : List Entry) : List UInt64 := l.flatMap encode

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

theorem store_low {i v : UInt64} {j : Nat} (h : j < 32) : (store m i v).read j = m.read j := by
  unfold store
  split
  next c =>
    rw [UInt64.lt_iff_toNat_lt, last_eq m] at c
    rw [Mem.read_set, place_eq c]; exact ite_eq_right (by omega)
  next => rfl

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
def bytesOf {n : UInt64} (t : Input n) : List UInt8 := t.bytes.toList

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

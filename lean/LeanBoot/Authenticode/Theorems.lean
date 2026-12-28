-- SPDX-License-Identifier: MIT
import LeanBoot.Authenticode.Refinement
import LeanBoot.Loader.Theorems
import LeanBoot.Sha256.Theorems

/-!
# What is hashed of a program: what follows from it

`prepare` is what the firmware does with the linked call. Two files with the same message are one file to the
loader, so they load as the same program (`loads_same`), and the three pieces that are hashed give the
hash of the message (`hash_right`).
-/

namespace LeanBoot.Core.Authenticode

open LeanBoot.Core.DeviceTree (bytes)
open LeanBoot.SecureBoot (Checked Unhashed)
open LeanBoot.Spec.Authenticode (Places message kept)

/-- What is known of a file whose places were found. -/
structure Found (file : Bytes) (p : Places) : Prop where
  /-- Where the checksum is. -/
  checksum : p.checksum = file.little 0x3c 4 + 88
  /-- The number of entries is always hashed. -/
  many : file.little 0x3c 4 + 136 ≤ p.entry
  /-- With 4 entries or fewer, there is none for the signatures. -/
  none_ : file.little (file.little 0x3c 4 + 132) 4 ≤ 4 →
    p.entry = file.size ∧ p.rest = file.size ∧ p.stop = file.size
  /-- With more there is one. -/
  some_ : 4 < file.little (file.little 0x3c 4 + 132) 4 →
    p.entry = file.little 0x3c 4 + 168 ∧ p.rest = file.little 0x3c 4 + 176
  /-- They are in order. -/
  order : p.rest ≤ p.stop
  /-- Signatures end the file. -/
  end_ : p.stop = file.size ∨ (p.stop < file.size ∧ file.little (file.little 0x3c 4 + 168) 4 = p.stop ∧
    p.stop + file.little (file.little 0x3c 4 + 172) 4 = file.size)

theorem places_found {file : Bytes} {p : Places} (h : Spec.Authenticode.places file = some p) :
    Found file p := by
  unfold Spec.Authenticode.places at h
  simp only at h
  generalize e : file.little 0x3c 4 = header at h
  by_cases c1 : file.size < header + 136 ∨ file.little (header + 24) 2 ≠ 0x20b
  · rw [ite_eq_left c1] at h; cases h
  rw [ite_eq_right c1] at h
  by_cases c2 : file.little (header + 132) 4 ≤ 4
  · rw [ite_eq_left c2] at h; cases h
    refine ⟨by rw [e], by rw [e]; dsimp only; omega, fun _ => ⟨rfl, rfl, rfl⟩, fun x => ?_, Nat.le_refl _, .inl rfl⟩
    rw [e] at x; omega
  rw [ite_eq_right c2] at h
  by_cases c3 : file.size < header + 176
  · rw [ite_eq_left c3] at h; cases h
  rw [ite_eq_right c3] at h
  by_cases c4 : file.little (header + 172) 4 = 0
  · rw [ite_eq_left c4] at h; cases h
    refine ⟨by rw [e], by rw [e]; dsimp only; omega, fun x => ?_, fun _ => by rw [e]; exact ⟨rfl, rfl⟩,
      by dsimp only; omega, .inl rfl⟩
    rw [e] at x; omega
  rw [ite_eq_right c4] at h
  by_cases c5 : header + 176 ≤ file.little (header + 168) 4 ∧
      file.little (header + 168) 4 + file.little (header + 172) 4 = file.size
  · rw [ite_eq_left c5] at h; cases h
    refine ⟨by rw [e], by rw [e]; dsimp only; omega, fun x => ?_, fun _ => by rw [e]; exact ⟨rfl, rfl⟩,
      c5.1, .inr ?_⟩
    · rw [e] at x; omega
    · rw [e]; exact ⟨by dsimp only; omega, rfl, c5.2⟩
  · rw [ite_eq_right c5] at h; cases h

/-- Where in the file byte `j` of the message is. -/
def source (p : Places) (j : Nat) : Nat :=
  if j < p.checksum then j else if j + 4 < p.entry then j + 4 else j + 4 + (p.rest - p.entry)

theorem Found.shape {file : Bytes} {p : Places} (h : Found file p) :
    88 ≤ p.checksum ∧ p.checksum + 48 ≤ p.entry ∧ p.entry ≤ p.rest ∧ p.rest ≤ p.stop ∧ p.stop ≤ file.size := by
  have a := h.checksum
  have b := h.many
  have c := h.order
  have d := h.end_
  by_cases m : file.little (file.little 0x3c 4 + 132) 4 ≤ 4
  · have := h.none_ m; omega
  · have := h.some_ (by omega); omega

theorem message_length {file : Bytes} {p : Places} (h : Found file p) :
    (message file p).length + 4 + (p.rest - p.entry) = p.stop := by
  have := h.shape
  unfold message
  simp only [List.length_append, Sha256.slice_length]
  omega

theorem message_getD {file : Bytes} {p : Places} (h : Found file p) {j : Nat}
    (hj : j < (message file p).length) : (message file p).getD j 0 = file.byte (source p j) := by
  have s := h.shape
  have l := message_length h
  unfold message source
  rw [Sha256.getD_append, List.length_append, Sha256.slice_length, Sha256.slice_length]
  by_cases a : j < p.checksum
  · rw [ite_eq_left (by omega), Sha256.getD_append, Sha256.slice_length, ite_eq_left a, ite_eq_left a,
      Sha256.slice_getD, ite_eq_left a, Nat.zero_add]
  · by_cases b : j + 4 < p.entry
    · rw [ite_eq_left (by omega), Sha256.getD_append, Sha256.slice_length, ite_eq_right a, ite_eq_right a,
        ite_eq_left b, Sha256.slice_getD, ite_eq_left (by omega)]
      congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_right a, ite_eq_right b, Sha256.slice_getD, ite_eq_left (by omega)]
      congr 1; omega

theorem little_congr {f g : Bytes} : ∀ {k p : Nat}, (∀ i, p ≤ i → i < p + k → f.byte i = g.byte i) →
    f.little p k = g.little p k
  | 0, _, _ => rfl
  | k + 1, p, h => by
    simp only [Bytes.little]
    rw [h p (Nat.le_refl _) (by omega), little_congr fun i h1 h2 => h i (by omega) (by omega)]

/-- The places are the same, and so is every byte that is hashed. -/
theorem same_places {f g : Bytes} {p q : Places} (hp : Found f p) (hq : Found g q)
    (h : message f p = message g q) : p = q ∧ ∀ j < (message f p).length,
      f.byte (source p j) = g.byte (source q j) := by
  have sp := hp.shape
  have sq := hq.shape
  have lp := message_length hp
  have lq := message_length hq
  have get : ∀ j < (message f p).length, f.byte (source p j) = g.byte (source q j) := fun j hj => by
    rw [← message_getD hp hj, h, message_getD hq (h ▸ hj)]
  rw [← h] at lq
  -- The header's place is hashed, wherever it is.
  have header : f.little 0x3c 4 = g.little 0x3c 4 := little_congr fun i h1 h2 => by
    have := get i (by omega)
    unfold source at this
    rwa [ite_eq_left (by omega), ite_eq_left (by omega)] at this
  have ck : p.checksum = q.checksum := by rw [hp.checksum, hq.checksum, header]
  have ap := hp.checksum
  have mp := hp.many
  have mq := hq.many
  -- And so is the number of entries.
  have many : f.little (f.little 0x3c 4 + 132) 4 = g.little (g.little 0x3c 4 + 132) 4 := by
    rw [← header]
    refine little_congr fun i h1 h2 => ?_
    have := get (i - 4) (by omega)
    have at_ : ∀ p : Places, p.checksum = f.little 0x3c 4 + 88 → f.little 0x3c 4 + 136 ≤ p.entry →
        source p (i - 4) = i := fun p h h' => by
      unfold source
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    rwa [at_ p ap mp, at_ q (by omega) (by omega)] at this
  refine ⟨?_, get⟩
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨a', b', c', d'⟩ := q
  simp only at *
  by_cases m : f.little (f.little 0x3c 4 + 132) 4 ≤ 4
  · have x := hp.none_ m
    have y := hq.none_ (many ▸ m)
    simp only at x y
    simp only [Places.mk.injEq]; omega
  · have x := hp.some_ (by omega)
    have y := hq.some_ (by omega)
    simp only at x y
    simp only [Places.mk.injEq]; omega

theorem kept_same {f g : Bytes} {p q : Places} (hp : Found f p) (hq : Found g q)
    (h : message f p = message g q) : kept f p = kept g q := by
  obtain ⟨e, get⟩ := same_places hp hq h
  subst e
  have s := hp.shape
  have l := message_length hp
  unfold kept
  congr 1
  funext i
  by_cases c : i < p.checksum ∨ (p.checksum + 4 ≤ i ∧ i < p.entry) ∨ (p.rest ≤ i ∧ i < p.stop)
  · rw [ite_eq_left c, ite_eq_left c]
    have from_ : ∀ j < (message f p).length, source p j = i → f.byte i = g.byte i := fun j hj e => by
      rw [← e]; exact get j hj
    unfold source at from_
    rcases c with c | c | c
    · exact from_ i (by omega) (ite_eq_left c)
    · exact from_ (i - 4) (by omega) (by rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega)
    · exact from_ (i - 4 - (p.rest - p.entry)) (by omega)
        (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega)
  · rw [ite_eq_right c, ite_eq_right c]

/-- Which bytes are hashed, as the promise says it. -/
theorem hashed_iff {file : Bytes} {p : Places} (h : Found file p) {i : Nat} (hi : i < p.stop) :
    (i < p.checksum ∨ (p.checksum + 4 ≤ i ∧ i < p.entry) ∨ (p.rest ≤ i ∧ i < p.stop)) ↔ ¬ Unhashed file i := by
  have s := h.shape
  have a := h.checksum
  unfold Unhashed Span.Holds
  simp only
  by_cases m : file.little (file.little 0x3c 4 + 132) 4 ≤ 4
  · have := h.none_ m; omega
  · have := h.some_ (by omega); omega

/-- What the firmware does with the linked call: it asks for the places, and refuses the file or hashes the
three pieces between them and puts zeros where nothing is hashed. -/
noncomputable def prepare (words : UInt64) (enough : 32 ≤ words.toNat) (others : Nat → UInt64) (file : Bytes) :
    Option Checked :=
  if file.size < 2 ^ 64 then
    (divider.running ⟨.ofNat file.size, words, enough⟩ (file.byte, others)).map fun p =>
      ⟨message file p, kept file p⟩
  else none

theorem prepare_found {words : UInt64} {enough : 32 ≤ words.toNat} {others : Nat → UInt64} {file : Bytes}
    {a : Checked} (h : prepare words enough others file = some a) :
    ∃ p, Found (bytes file.size file.byte) p ∧ a = ⟨message file p, kept file p⟩ := by
  unfold prepare at h
  by_cases c : file.size < 2 ^ 64
  · rw [ite_eq_left c, divider_kept.equal] at h
    simp only [divider] at h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt c] at h
    obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp h
    exact ⟨p, places_found h1, h2.symm⟩
  · rw [ite_eq_right c] at h; cases h

theorem bytes_little {file : Bytes} {i k : Nat} (h : i + k ≤ file.size) :
    (bytes file.size file.byte).little i k = file.little i k :=
  little_congr fun j _ _ => ite_eq_left (show j < file.size by omega)

/-- The bytes past the end of a file do not matter. -/
theorem Found.whole {file : Bytes} {p : Places} (h : Found (bytes file.size file.byte) p) : Found file p := by
  have s := h.shape
  have a := h.checksum
  have b := h.many
  have size : (bytes file.size file.byte).size = file.size := rfl
  have c := h.none_
  have d := h.some_
  have e := h.end_
  rw [size] at s c e
  have header : (bytes file.size file.byte).little 0x3c 4 = file.little 0x3c 4 :=
    bytes_little (show 0x3c + 4 ≤ file.size by omega)
  rw [header] at a b c d e
  have many : (bytes file.size file.byte).little (file.little 0x3c 4 + 132) 4 =
      file.little (file.little 0x3c 4 + 132) 4 := bytes_little (by omega)
  rw [many] at c d
  by_cases m : file.little (file.little 0x3c 4 + 132) 4 ≤ 4
  · exact ⟨a, b, c, d, h.order, .inl (c m).2.2⟩
  · have x := d (by omega)
    have start : (bytes file.size file.byte).little (file.little 0x3c 4 + 168) 4 =
      file.little (file.little 0x3c 4 + 168) 4 := bytes_little (by omega)
    have length : (bytes file.size file.byte).little (file.little 0x3c 4 + 172) 4 =
      file.little (file.little 0x3c 4 + 172) 4 := bytes_little (by omega)
    rw [start, length] at e
    exact ⟨a, b, c, d, h.order, e⟩

theorem prepare_places {words : UInt64} {enough : 32 ≤ words.toNat} {others : Nat → UInt64} {file : Bytes}
    {a : Checked} (h : prepare words enough others file = some a) :
    ∃ p, Found file p ∧ a = ⟨message file p, kept file p⟩ :=
  let ⟨p, f, e⟩ := prepare_found h
  ⟨p, f.whole, e⟩

/-- The message as the bytes of the file at some places in order. -/
theorem message_places {file : Bytes} {p : Places} (h : Found file p) :
    message file p = ((List.range (message file p).length).map (source p)).map file.byte := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have := message_getD h h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  simp only [this, List.getElem_map, List.getElem_range]

theorem source_mem {file : Bytes} {p : Places} (h : Found file p) (i : Nat) :
    i ∈ (List.range (message file p).length).map (source p) ↔ i < p.stop ∧ ¬ Unhashed file i := by
  have s := h.shape
  have l := message_length h
  simp only [List.mem_map, List.mem_range]
  constructor
  · intro ⟨j, hj, e⟩
    unfold source at e
    have x : i < p.stop ∧ (i < p.checksum ∨ (p.checksum + 4 ≤ i ∧ i < p.entry) ∨ (p.rest ≤ i ∧ i < p.stop)) := by
      split at e
      · omega
      · split at e <;> omega
    exact ⟨x.1, (hashed_iff h x.1).mp x.2⟩
  · intro ⟨h1, h2⟩
    unfold source
    rcases (hashed_iff h h1).mpr h2 with c | c | c
    · exact ⟨i, by omega, ite_eq_left c⟩
    · exact ⟨i - 4, by omega, by rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega⟩
    · exact ⟨i - 4 - (p.rest - p.entry), by omega,
        by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega⟩

theorem source_order {file : Bytes} {p : Places} (h : Found file p) (k : Nat) :
    ((List.range k).map (source p)).Pairwise (· < ·) := by
  have s := h.shape
  refine List.Pairwise.map _ (fun a b (hab : a < b) => ?_) List.pairwise_lt_range
  unfold source
  split <;> split <;> (try split) <;> (try split) <;> omega

/-- Whatever a loader does with one of two files with the same message, it does with the other. -/
theorem loads_same {words : UInt64} {enough : 32 ≤ words.toNat} {others : Nat → UInt64} {f g : Bytes}
    {a b : Checked} (ha : prepare words enough others f = some a) (hb : prepare words enough others g = some b)
    (h : a.message = b.message) (r : Loader.Room) : Loader.plan r a.kept = Loader.plan r b.kept := by
  obtain ⟨p, hp, rfl⟩ := prepare_places ha
  obtain ⟨q, hq, rfl⟩ := prepare_places hb
  exact congrArg _ (kept_same hp hq h)

/-- The three pieces of a file that the firmware hashes, one after the other. -/
def pieces (file : Bytes) (p : Places) : List Bytes :=
  [⟨p.checksum, file.byte⟩, ⟨p.entry - (p.checksum + 4), fun i => file.byte (p.checksum + 4 + i)⟩,
    ⟨p.stop - p.rest, fun i => file.byte (p.rest + i)⟩]

/-- Hashing them gives the SHA-256 hash of the message. -/
theorem hash_right {words : UInt64} (enough : 32 ≤ words.toNat) {file : Bytes} (small : file.size < 2 ^ 64)
    {p : Places} (h : Found file p) (others : Nat → UInt64) :
    Sha256.hash words enough (pieces file p) others =
      (List.range 4).map (LeanSha256.Spec.digest (message file p)).word := by
  have s := h.shape
  have e : message file p = (pieces file p).flatMap fun q => q.slice 0 q.size := by
    simp only [pieces, message, List.flatMap_cons, List.flatMap_nil, List.append_nil, Bytes.slice,
      Nat.zero_add, List.append_assoc]
  rw [e]
  refine Sha256.hash_eq enough (fun q hq => ?_) others
  simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> dsimp only <;> omega

end LeanBoot.Core.Authenticode

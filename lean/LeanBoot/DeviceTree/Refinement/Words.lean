-- SPDX-License-Identifier: MIT
import LeanBoot.DeviceTree.Impl
import LeanBoot.DeviceTree.Spec
import LeanBoot.Memory.Refinement

/-!
# Device tree reader: the running code answers what the specification says

`Shows m answer` says that the core's words stand for an answer. Each function of the core
gets one theorem: the words it leaves show what the specification answers, it changes
only the words it owns, and its loops made no more than a stated number of rounds.
-/

-- A chain of stores is simplified by one list of rules, not all of use in each place.
set_option linter.unusedSimpArgs false

namespace LeanBoot.Core.DeviceTree

open LeanBoot.Spec.DeviceTree
open Mem (word put)

variable {n w : UInt64}

/-! ## What the words mean -/

/-- The number the core uses for a kind of finding. -/
def code : Kind → Nat
  | .memory => 1
  | .reserved => 2
  | .unmapped => 3
  | .pool => 4
  | .distributor => 5
  | .cpuInterface => 6
  | .timer => 7
  | .psci => 8
  | .virtio => 9
  | .uart => 10
  | .clock => 11
  | .window => 12
  | .kept => 13

/-- The number in word `k` of a finding. -/
def field (f : Finding) : Nat → Nat
  | 0 => code f.kind
  | 1 => f.name.start
  | 2 => f.name.length
  | 3 => f.range.start
  | 4 => f.range.length
  | 5 => f.interrupt
  | 6 => f.flag.toNat
  | _ => f.link

/-- The words hold these findings. -/
structure Holds (m : Mem w) (found : List Finding) : Prop where
  /-- Word 1 counts them. -/
  count : (m.read 1).toNat = found.length
  /-- They fit. -/
  fits : found.length ≤ (w.toNat - 32) / 8
  /-- Each is in its 8 words. -/
  each : ∀ i, ∀ h : i < found.length, ∀ k < 8,
    (m.read (32 + 8 * i + k)).toNat = field found[i] k

/-- The words stand for an answer. -/
def Shows (m : Mem w) : Answer → Prop
  | .ok found => m.read 0 = 0 ∧ Holds m found
  | .error .malformed => m.read 0 = 1
  | .error .full => m.read 0 = 2

/-- Of the first 32 words, only these have changed. -/
def Keeps (changed : List Nat) (m m' : Mem w) : Prop :=
  ∀ j < 32, j ∉ changed → m'.read j = m.read j

/-- What a step of the core did: its answer, the words it changed and its rounds. -/
structure Did (changed : List Nat) (m m' : Mem w) (answer : Answer) (rounds : Nat) : Prop where
  /-- The words show the answer. -/
  shows_ : Shows m' answer
  /-- No other of the first words changed. -/
  keeps : Keeps changed m m'
  /-- The rounds its loops made. -/
  rounds : m'.rounds ≤ m.rounds + rounds

theorem Holds.put {m : Mem w} {found : List Finding} (h : Holds m found) (i v : UInt64)
    (hi : i.toNat < 32) (h1 : i.toNat ≠ 1) : Holds (m.put i v hi) found where
  count := by rw [Mem.read_put, ite_eq_right (Ne.symm h1)]; exact h.count
  fits := h.fits
  each j hj k hk := by rw [Mem.read_put, ite_eq_right (by omega)]; exact h.each j hj k hk

theorem Holds.tick {m : Mem w} {found : List Finding} (h : Holds m found) : Holds m.tick found :=
  ⟨h.count, h.fits, h.each⟩

theorem Keeps.refl (l : List Nat) (m : Mem w) : Keeps l m m := fun _ _ _ => rfl

theorem Keeps.trans {l : List Nat} {a b c : Mem w} (h : Keeps l a b) (h' : Keeps l b c) :
    Keeps l a c := fun j hj hl => (h' j hj hl).trans (h j hj hl)

theorem Keeps.mono {l l' : List Nat} {a b : Mem w} (h : Keeps l a b) (hl : l ⊆ l') :
    Keeps l' a b := fun j hj hn => h j hj fun x => hn (hl x)

theorem Keeps.put {l : List Nat} {a b : Mem w} (h : Keeps l a b) (i v : UInt64)
    (hi : i.toNat < 32) (hl : i.toNat ∈ l) : Keeps l a (b.put i v hi) := fun j hj hn => by
  rw [Mem.read_put, ite_eq_right fun (e : j = i.toNat) => hn (e ▸ hl)]; exact h j hj hn

theorem Did.mono {l l' : List Nat} {m m' : Mem w} {a : Answer} {r r' : Nat} (h : Did l m m' a r)
    (hl : l ⊆ l') (hr : r ≤ r') : Did l' m m' a r' :=
  ⟨h.shows_, h.keeps.mono hl, Nat.le_trans h.rounds (Nat.add_le_add_left hr _)⟩

/-! ## Findings -/

/-- Words 4, 5 and 9 to 12 hold all of a finding but its range. -/
structure Making (m : Mem w) (f : Finding) : Prop where
  /-- Word 9 is its kind. -/
  kind : (m.read 9).toNat = code f.kind
  /-- Word 4 is where its name starts. -/
  start : (m.read 4).toNat = f.name.start
  /-- Word 5 is its name's length. -/
  length : (m.read 5).toNat = f.name.length
  /-- Word 10 is its interrupt. -/
  interrupt : (m.read 10).toNat = f.interrupt
  /-- Word 11 is its flag. -/
  flag : (m.read 11).toNat = f.flag.toNat
  /-- Word 12 is its link. -/
  link : (m.read 12).toNat = f.link

theorem room_eq (m : Mem w) : (room w).toNat = (w.toNat - 32) / 8 := by
  have := m.room
  have := w.toNat_lt
  simp only [room, UInt64.toNat_div, UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  omega

theorem append_did {m : Mem w} {found : List Finding} {f : Finding} (h : Holds m found)
    (hf : Making m f) (start length : UInt64) :
    Did [0, 1] m (append m start length)
      (add ((w.toNat - 32) / 8) found { f with range := ⟨start.toNat, length.toNat⟩ }) 0 := by
  have hr := room_eq m
  have hw := w.toNat_lt
  have hc := h.count
  unfold append add
  by_cases c : m.word 1 < room w
  · have c' : found.length < (w.toNat - 32) / 8 := by
      rw [UInt64.lt_iff_toNat_lt, hr, Mem.word_eq] at c
      rwa [← hc]
    have at_ : ∀ k : UInt64, k.toNat < 8 →
        (32 + m.read 1 * 8 + k).toNat = 32 + 8 * found.length + k.toNat := by
      intro k hk
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod, hc]
      omega
    rw [dite_eq_left c, ite_eq_left c']
    have e0 := at_ 0 (by decide)
    have e1 := at_ 1 (by decide)
    have e2 := at_ 2 (by decide)
    have e3 := at_ 3 (by decide)
    have e4 := at_ 4 (by decide)
    have e5 := at_ 5 (by decide)
    have e6 := at_ 6 (by decide)
    have e7 := at_ 7 (by decide)
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at e0 e1 e2 e3 e4 e5 e6 e7
    have big : ∀ j, ∀ a < 32, (a = 32 + 8 * found.length + j) = False := by
      intro j a ha; simp; omega
    refine ⟨⟨by simp, ?_, ?_, ?_⟩, ?_, by simp⟩
    · simp only [Mem.read_put, Mem.read_set, Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceLT, reduceIte, e0, e1, e2, e3, e4, e5, e6, e7, big, ite_false, ite_true, hc]
      simp [hc]; omega
    · simp; omega
    · intro i hi k hk
      simp only [List.length_append, List.length_singleton] at hi
      by_cases e : i = found.length
      · subst e
        have k8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
        have far : ∀ j a, a < 32 → (32 + 8 * found.length + j = a) = False := by
          intro j a ha; simp; omega
        rcases k8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [Mem.read_put, Mem.read_set, Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow,
            Nat.reduceMod, Nat.reduceLT, reduceIte, e0, e1, e2, e3, e4, e5, e6, e7, big, far]
           simp [field, hf.kind, hf.start, hf.length, hf.interrupt, hf.flag, hf.link])
      · have hi' : i < found.length := by omega
        have ne : ∀ j < 8, (32 + 8 * i + k = 32 + 8 * found.length + j) = False := by
          intro j _; simp; omega
        have := h.each i hi' k hk
        have ne1 : (32 + 8 * i + k = 1) = False := by simp; omega
        have ne0 : (32 + 8 * i + k = 0) = False := by simp
        simp only [Mem.read_put, Mem.read_set, Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceLT, reduceIte, e0, e1, e2, e3, e4, e5, e6, e7, ne, ne0, ne1, big, List.getElem_append_left hi', this]
    · intro j hj hn
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      simp only [Mem.read_put, Mem.read_set, Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceLT, reduceIte, e0, e1, e2, e3, e4, e5, e6, e7, big _ j hj, hn.1, hn.2]
  · have c' : ¬ found.length < (w.toNat - 32) / 8 := by
      rw [UInt64.lt_iff_toNat_lt, hr, Mem.word_eq] at c
      rwa [← hc]
    rw [dite_eq_right c, ite_eq_right c']
    exact ⟨by simp [Shows], (Keeps.refl _ m).put _ _ _ (by simp), by simp⟩

theorem place_did {m : Mem w} {found : List Finding} {f : Finding} (h : Holds m found)
    (hf : Making m f) (h0 : m.read 0 = 1) (start length : UInt64) :
    Did [0, 1] m (place m start length)
      (Spec.DeviceTree.place ((w.toNat - 32) / 8) found
        { f with range := ⟨start.toNat, length.toNat⟩ }) 0 := by
  have hl := length.toNat_lt
  have hs := start.toNat_lt
  unfold place Spec.DeviceTree.place
  by_cases c : length = 0
  · subst c
    simp only [UInt64.toNat_ofNat, ite_true, Nat.zero_mod]
    exact ⟨⟨by simp, h.put _ _ _ (by simp)⟩, (Keeps.refl _ m).put _ _ _ (by simp), by simp⟩
  · have c' : length.toNat ≠ 0 := fun e => c (UInt64.toNat_inj.mp e)
    rw [ite_eq_right c, ite_eq_right c']
    have e : (start ≤ 0 - length) ↔ start.toNat + length.toNat ≤ 2 ^ 64 := by
      simp only [UInt64.le_iff_toNat_le, UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.zero_mod]
      omega
    by_cases c2 : start ≤ 0 - length
    · rw [ite_eq_left c2, ite_eq_left (show Span.Inside ⟨start.toNat, length.toNat⟩ _ from e.mp c2)]; exact append_did h hf start length
    · rw [ite_eq_right c2, ite_eq_right fun x : Span.Inside ⟨start.toNat, length.toNat⟩ _ => c2 (e.mpr x)]
      exact ⟨h0, Keeps.refl _ m, by simp⟩

end LeanBoot.Core.DeviceTree

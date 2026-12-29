-- SPDX-License-Identifier: MIT
import LeanBoot.DeviceTree.Refinement.Linked
import LeanBoot.Loader.Impl
import LeanBoot.Loader.Spec
import LeanBoot.Rows.Refinement

/-!
# Program loader: what the specification accepts

The parts of an accepted program lie in the order of their addresses, inside the program and
inside the file, and every word to relocate is inside the program.
-/

namespace LeanBoot.Spec.Loader

open LeanBoot.Core (little_lt)

/-- Parts that can be copied side by side. -/
structure Laid (size pages : Nat) (ps : List Part) : Prop where
  /-- Each reads inside the file and stays inside its own pages. -/
  each : ∀ p ∈ ps, p.source.start + p.source.length ≤ size ∧ p.source.start < 2 ^ 32 ∧
    p.source.length ≤ 4096 * p.pages ∧ p.stop ≤ stop ps
  /-- Each ends before the next starts. -/
  order : ps.Pairwise fun a b => a.stop ≤ b.first
  /-- The last ends inside the program. -/
  fits : stop ps ≤ pages

theorem stop_append (ps : List Part) (p : Part) : stop (ps ++ [p]) = p.stop := by
  simp [stop]

theorem Laid.add {size pages : Nat} {ps : List Part} (l : Laid size pages ps) {p : Part}
    (h0 : stop ps ≤ p.first) (h1 : p.stop ≤ pages)
    (h2 : p.source.start + p.source.length ≤ size) (h3 : p.source.start < 2 ^ 32)
    (h4 : p.source.length ≤ 4096 * p.pages) : Laid size pages (ps ++ [p]) where
  each q hq := by
    rw [stop_append]
    have : p.first ≤ p.stop := Nat.le_add_right ..
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨a, b, c, d⟩ := l.each q hq
      exact ⟨a, b, c, by omega⟩
    · rw [List.mem_singleton.mp hq]; exact ⟨h2, h3, h4, Nat.le_refl _⟩
  order := by
    refine List.pairwise_append.mpr ⟨l.order, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.mp hb]
    exact Nat.le_trans (l.each a ha).2.2.2 h0
  fits := by rw [stop_append]; exact h1

theorem part_ok {file : Bytes} {at0 pages i at_ : Nat} {p : Part}
    (h : part file at0 pages i at_ = .ok p) (le : at_ ≤ pages) :
    at_ ≤ p.first ∧ p.stop ≤ pages ∧ p.source.start + p.source.length ≤ file.size ∧
      p.source.start < 2 ^ 32 ∧ p.source.length ≤ 4096 * p.pages := by
  unfold part at h
  dsimp only at h
  have b := little_lt file 4 (at0 + 40 * i + 20)
  generalize file.little (at0 + 40 * i + 20) 4 = place at h b
  generalize (if file.little (at0 + 40 * i + 8) 4 = 0 then _ else _) = size at h
  generalize file.little (at0 + 40 * i + 16) 4 = held at h
  split at h
  · cases h; exact ⟨Nat.le_refl _, le, by simp, by simp, by simp⟩
  · split at h
    · cases h
    · split at h
      · next c =>
        cases h
        obtain ⟨-, c1, c2, c3⟩ := c
        refine ⟨c1, c2, ?_, ?_, ?_⟩ <;> dsimp only <;> split <;> simp only [up] <;> omega
      · cases h

theorem parts_ok {file : Bytes} {headers at0 pages : Nat} (h0 : headers ≤ file.size)
    (h1 : up headers ≤ pages) : ∀ {count ps}, parts file headers at0 pages count = .ok ps →
      ps.length = count + 1 ∧ Laid file.size pages ps := by
  intro count
  induction count with
  | zero =>
    intro ps h
    cases h
    refine ⟨rfl, ⟨fun p hp => ?_, List.pairwise_singleton _ _, ?_⟩⟩
    · rw [List.mem_singleton.mp hp]
      refine ⟨by simpa using h0, by simp, ?_, Nat.le_refl _⟩
      simp only [up]; omega
    · simpa [stop, Part.stop] using h1
  | succ k ih =>
    intro ps h
    unfold parts at h
    cases e : parts file headers at0 pages k with
    | error => rw [e] at h; cases h
    | ok before =>
      rw [e] at h
      obtain ⟨len, laid⟩ := ih e
      simp only [bind, Except.bind] at h
      cases e' : part file at0 pages k (stop before) with
      | error => rw [e'] at h; cases h
      | ok new =>
        rw [e'] at h
        cases h
        obtain ⟨a, b, c, d, f⟩ := part_ok e' laid.fits
        exact ⟨by simp [len], laid.add a b c d f⟩

theorem parts_error {file : Bytes} {headers at0 pages k : Nat} {why : Refusal}
    (h : parts file headers at0 pages k = .error why) :
    ∀ {count}, k ≤ count → parts file headers at0 pages count = .error why := by
  intro count le
  induction le with
  | refl => exact h
  | step _ ih => unfold parts; rw [ih]; rfl

theorem place_ok {size address length p : Nat} {ps : List Part}
    (l : ∀ q ∈ ps, q.source.start + q.source.length ≤ size ∧ q.source.start < 2 ^ 32)
    (h : place ps address length = some p) :
    p + length ≤ size ∧ p < 2 ^ 32 + address := by
  unfold place at h
  suffices ∀ (ps : List Part) (found : Option Nat),
      (∀ q ∈ ps, q.source.start + q.source.length ≤ size ∧ q.source.start < 2 ^ 32) →
      (∀ p, found = some p → p + length ≤ size ∧ p < 2 ^ 32 + address) →
      ∀ p, ps.foldl (fun found p => if p.gives address length then
        some (p.source.start + (address - 4096 * p.first)) else found) found = some p →
        p + length ≤ size ∧ p < 2 ^ 32 + address from
    this ps none l (fun _ h => nomatch h) p h
  intro ps
  induction ps with
  | nil => exact fun _ _ h p e => h p e
  | cons q ps ih =>
    intro found l h p e
    refine ih _ (fun r hr => l r (List.mem_cons_of_mem _ hr)) (fun p' e' => ?_) p e
    dsimp only at e'
    split at e'
    · next g =>
      cases e'
      have := l q List.mem_cons_self
      simp only [Part.gives, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at g
      omega
    · exact h p' e'

/-- The answer to call `k` for the next word, counted from 0, each call going on where the one
before it ended. After a last answer every answer is the same. -/
def steps (file : Bytes) (pages : Nat) : (k : Nat) → Cursor → Next
  | 0, c => next file pages c
  | k + 1, c => match next file pages c with
    | .word _ c => steps file pages k c
    | last => last

theorem steps_last {file : Bytes} {pages : Nat} {c : Cursor} {x : Next}
    (h : next file pages c = x) (last : ∀ o c, x ≠ .word o c) (k : Nat) :
    steps file pages k c = x := by
  cases k with
  | zero => exact h
  | succ k =>
    unfold steps
    split
    · next e => exact absurd (h.symm.trans e) (last _ _)
    · exact h

end LeanBoot.Spec.Loader

/-!
# Program loader: walking the table of relocations

The loop of the core takes the steps of `walk` in the specification.
-/

namespace LeanBoot.Core.Loader

open LeanBoot.Spec.Loader (Cursor Next)
open Mem (word put)
open Rows

variable {n w : UInt64} (t : Input n) {m m' : Mem w}

theorem load_eq (i : UInt64) (h : i.toNat + 4 ≤ 2 ^ 64) :
    (load t i).toNat = t.view.little i.toNat 4 := word_eq t i h

theorem load_lt (i : UInt64) (h : i.toNat + 4 ≤ 2 ^ 64) : (load t i).toNat < 4294967296 := by
  rw [load_eq t i h]; exact little_lt _ 4 _

theorem half_lt (i : UInt64) (h : i.toNat + 2 ≤ 2 ^ 64) : (t.half i).toNat < 65536 := by
  rw [half_eq t i h]; exact little_lt _ 2 _

/-- The place in the table that the words hold. -/
noncomputable def cursor (m : Mem w) : Cursor :=
  ⟨(m.read 6).toNat, (m.read 7).toNat, (m.read 8).toNat, (m.read 9).toNat⟩

/-- A place that opening a file, or a step from such a place, leads to. -/
structure Sane (n : Nat) (c : Cursor) : Prop where
  /-- The block ends after what is read next. -/
  inside : c.at_ ≤ c.stop
  /-- It ends in the table. -/
  block : c.stop ≤ c.last
  /-- Whole entries are left. -/
  even : (c.stop - c.at_) % 2 = 0
  /-- The table is in the file. -/
  fits : c.last ≤ n
  /-- Places are small. -/
  small : c.last < 2 ^ 34
  /-- So are addresses. -/
  page : c.page < 2 ^ 32

/-- What the words show after a look for the next word to relocate. -/
def Shows (m : Mem w) : Next → Prop
  | .word offset c => m.read 0 = 0 ∧ (m.read 13).toNat = offset ∧ cursor m = c
  | .finished => m.read 0 = 1
  | .malformed => m.read 0 = 2

/-- What the caller reads in the words. -/
noncomputable def shown (m : Mem w) : Next :=
  if m.read 0 = 0 then .word (m.read 13).toNat (cursor m)
  else if m.read 0 = 1 then .finished
  else .malformed

theorem Shows.eq {x : Next} (h : Shows m x) : shown m = x := by
  unfold shown
  cases x with
  | word o c => rw [ite_eq_left h.1, h.2.1, h.2.2]
  | finished => simp [show m.read 0 = 1 from h]
  | malformed => simp [show m.read 0 = 2 from h]

/-- A call for the next word. `goes c x` says that the call after it starts from `c`. -/
structure Walked (m m' : Mem w) (file : Bytes) (x : Next) : Prop where
  /-- The answer is there. -/
  shows : Shows m' x
  /-- The size of the program is as it was. -/
  pages : m'.read 1 = m.read 1
  /-- The place is still one to go on from. -/
  sane : Sane file.size (cursor m')
  /-- Once there is no word more, there never is one. -/
  stays : (∀ o c, x ≠ .word o c) → ∀ most,
    Spec.Loader.walk file (m.read 1).toNat (most + 1) (cursor m') = x
  /-- A round for each look. -/
  rounds : m'.rounds ≤ m.rounds + file.size + 1

theorem walk_did (h : Sane n.toNat (cursor m)) (hp : (m.read 1).toNat ≤ 2 ^ 20) :
    Walked m (walk t m) t.view (Spec.Loader.next t.view (m.read 1).toNat (cursor m)) := by
  have view : t.view.size = n.toNat := rfl
  generalize hx : Spec.Loader.next t.view (m.read 1).toNat (cursor m) = answer
  unfold Spec.Loader.next at hx
  have budget : (cursor m).last - (cursor m).at_ + 1 ≤ t.view.size + 1 := by
    have := h.fits; omega
  unfold walk
  refine loop_rule (P := fun left _ m' => Sane n.toNat (cursor m') ∧ m'.read 0 = 2 ∧
      m'.read 1 = m.read 1 ∧ m'.rounds + left ≤ m.rounds + t.view.size + 1 ∧
      0 < left + 1 ∧ (cursor m').last - (cursor m').at_ + 1 ≤ left ∧
      Spec.Loader.walk t.view (m.read 1).toNat left (cursor m') = answer)
    (Q := fun m' => Walked m m' t.view answer) ?_ ?_ ?_
  · rintro left x m' ⟨sane, z, p1, r, -, le, e⟩
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := sane
    have c0 : (m'.read 6).toNat ≤ (m'.read 7).toNat := i1
    have c1 : (m'.read 7).toNat ≤ (m'.read 8).toNat := i2
    have c2 : ((m'.read 7).toNat - (m'.read 6).toNat) % 2 = 0 := i3
    have c3 : (m'.read 8).toNat < 2 ^ 34 := i5
    have c4 : (m'.read 9).toNat < 2 ^ 32 := i6
    have le : (m'.read 8).toNat - (m'.read 6).toNat + 1 ≤ left + 1 := le
    have six : word m'.tick 6 = m'.read 6 := Mem.word_eq ..
    have seven : word m'.tick 7 = m'.read 7 := Mem.word_eq ..
    have eight : word m'.tick 8 = m'.read 8 := Mem.word_eq ..
    have nine : word m'.tick 9 = m'.read 9 := Mem.word_eq ..
    have one : word m'.tick 1 = m.read 1 := (Mem.word_eq ..).trans p1
    dsimp only
    rw [six, seven, eight, nine, one]
    unfold Spec.Loader.walk at e
    have same : (cursor m').at_ = (cursor m').stop ↔ m'.read 6 = m'.read 7 := UInt64.toNat_inj
    have same' : (cursor m').at_ = (cursor m').last ↔ m'.read 6 = m'.read 8 := UInt64.toNat_inj
    simp only [same, same'] at e
    by_cases b : m'.read 6 = m'.read 7
    · rw [ite_eq_left b] at e ⊢
      by_cases l : m'.read 6 = m'.read 8
      · rw [ite_eq_left l] at e ⊢
        subst e
        have cur : cursor (m'.tick.put 0 1) = cursor m' := by simp [cursor]
        refine ⟨by simp [Shows], by simp [p1], cur ▸ ⟨i1, i2, i3, i4, i5, i6⟩, fun _ most => ?_,
          by simp only [Mem.rounds_put, Mem.rounds_tick]; omega⟩
        rw [cur]
        unfold Spec.Loader.walk
        simp only [same, same', b, ite_true]
        rw [ite_eq_left (b ▸ l)]
      · rw [ite_eq_right l] at e ⊢
        have a4 : (m'.read 6 + 4).toNat = (m'.read 6).toNat + 4 := by
          simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
        have s := load_eq t (m'.read 6 + 4) (by omega)
        have sl := load_lt t (m'.read 6 + 4) (by omega)
        have pg := load_eq t (m'.read 6) (by omega)
        have pl := load_lt t (m'.read 6) (by omega)
        rw [a4] at s
        generalize load t (m'.read 6 + 4) = size at s sl
        have sum : (m'.read 6 + size).toNat = (m'.read 6).toNat + size.toNat := by
          rw [UInt64.toNat_add]; omega
        have cond : (8 ≤ size ∧ size % 2 = 0 ∧ m'.read 6 + size ≤ m'.read 8) ↔
            (8 ≤ t.view.little ((m'.read 6).toNat + 4) 4 ∧
              t.view.little ((m'.read 6).toNat + 4) 4 % 2 = 0 ∧
              (m'.read 6).toNat + t.view.little ((m'.read 6).toNat + 4) 4 ≤ (m'.read 8).toNat) := by
          rw [← s, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, sum]
          simp only [UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        by_cases c : 8 ≤ size ∧ size % 2 = 0 ∧ m'.read 6 + size ≤ m'.read 8
        · replace e := (ite_eq_left (cond.mp c)).symm.trans e
          simp only [cursor] at e
          rw [ite_eq_left c]
          have c' := cond.mp c
          rw [← s] at c' e
          have a8 : (m'.read 6 + 8).toNat = (m'.read 6).toNat + 8 := by
            simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
          have cur : cursor (put (put (put m'.tick 9 (load t (m'.read 6))) 7 (m'.read 6 + size)) 6
              (m'.read 6 + 8)) = ⟨(m'.read 6).toNat + 8, (m'.read 6).toNat + size.toNat,
                (m'.read 8).toNat, t.view.little (m'.read 6).toNat 4⟩ := by
            simp [cursor, a8, sum, pg]
          have i4 : (m'.read 8).toNat ≤ n.toNat := i4
          refine ⟨?_, by simp [z], by simp [p1], by
            simp only [Mem.rounds_put, Mem.rounds_tick]; omega, by omega, ?_, ?_⟩
          · rw [cur]
            exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, i4, c3,
              by simp only; omega⟩
          · rw [cur]; simp only; omega
          · rw [cur]; exact e
        · replace e := (ite_eq_right fun x => c (cond.mpr x)).symm.trans e
          rw [ite_eq_right c]
          subst e
          refine ⟨z, by simpa using p1, ⟨i1, i2, i3, i4, i5, i6⟩, fun _ most => ?_,
            by simp only [Mem.rounds_tick]; omega⟩
          have : cursor m'.tick = cursor m' := rfl
          rw [this]
          unfold Spec.Loader.walk
          simp only [same, same', b, ite_true]
          rw [ite_eq_right (b ▸ l), ite_eq_right fun x => c (cond.mpr (by simpa [cursor, b] using x))]
    · rw [ite_eq_right b] at e ⊢
      have ne : (m'.read 6).toNat ≠ (m'.read 7).toNat := fun x => b (UInt64.toNat_inj.mp x)
      have s := half_eq t (m'.read 6) (by omega)
      have sl := half_lt t (m'.read 6) (by omega)
      generalize t.half (m'.read 6) = entry at s sl
      have a2 : (m'.read 6 + 2).toNat = (m'.read 6).toNat + 2 := by
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
      have off : (m'.read 9 + entry % 4096).toNat = (m'.read 9).toNat + entry.toNat % 4096 := by
        simp only [UInt64.toNat_add, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow,
          Nat.reduceMod]
        omega
      have none_ : entry / 4096 = 0 ↔ t.view.little (cursor m').at_ 2 / 4096 = 0 := by
        rw [show (cursor m').at_ = (m'.read 6).toNat from rfl, ← s, ← UInt64.toNat_inj]
        simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      have good : (entry / 4096 = 10 ∧ m'.read 9 + entry % 4096 + 8 ≤ 4096 * m.read 1) ↔
          (t.view.little (cursor m').at_ 2 / 4096 = 10 ∧ (cursor m').page +
            t.view.little (cursor m').at_ 2 % 4096 + 8 ≤ 4096 * (m.read 1).toNat) := by
        have e1 : (entry / 4096).toNat = entry.toNat / 4096 := by simp
        have e2 : (m'.read 9 + entry % 4096 + 8).toNat =
            (m'.read 9).toNat + entry.toNat % 4096 + 8 := by
          rw [UInt64.toNat_add, off]
          simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
          omega
        have e3 : (4096 * m.read 1).toNat = 4096 * (m.read 1).toNat := by
          simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
          omega
        rw [show (cursor m').at_ = (m'.read 6).toNat from rfl, ← s, ← UInt64.toNat_inj,
          UInt64.le_iff_toNat_le, e1, e2, e3]
        exact Iff.rfl
      have sane' : Sane n.toNat { cursor m' with at_ := (cursor m').at_ + 2 } :=
        ⟨by simp only [cursor]; omega, i2, by simp only [cursor]; omega, i4, i5, i6⟩
      by_cases c : entry / 4096 = 0
      · rw [ite_eq_left (none_.mp c)] at e
        rw [ite_eq_left c]
        have cur : cursor (put m'.tick 6 (m'.read 6 + 2)) =
            { cursor m' with at_ := (cursor m').at_ + 2 } := by simp [cursor, a2]
        refine ⟨cur ▸ sane', by simp [z], by simp [p1], by
          simp only [Mem.rounds_put, Mem.rounds_tick]; omega, by omega, ?_, by rw [cur]; exact e⟩
        rw [cur]; simp only [cursor]; omega
      · rw [ite_eq_right fun x => c (none_.mpr x)] at e
        rw [ite_eq_right c]
        by_cases d : entry / 4096 = 10 ∧ m'.read 9 + entry % 4096 + 8 ≤ 4096 * m.read 1
        · rw [ite_eq_left (good.mp d)] at e
          rw [ite_eq_left d]
          subst e
          have cur : cursor (put (put (put m'.tick 6 (m'.read 6 + 2)) 13
              (m'.read 9 + entry % 4096)) 0 0) =
              { cursor m' with at_ := (cursor m').at_ + 2 } := by simp [cursor, a2]
          refine ⟨⟨by simp, ?_, cur⟩, by simp [p1], cur ▸ sane',
            fun x => absurd rfl (x _ _), by
              simp only [Mem.rounds_put, Mem.rounds_tick]; omega⟩
          simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
          rw [ite_eq_right (by decide), ite_eq_left trivial, off, s]; rfl
        · rw [ite_eq_right fun x => d (good.mpr x)] at e
          rw [ite_eq_right d]
          subst e
          refine ⟨z, by simpa using p1, ⟨i1, i2, i3, i4, i5, i6⟩, fun _ most => ?_,
            by simp only [Mem.rounds_tick]; omega⟩
          have : cursor m'.tick = cursor m' := rfl
          rw [this]
          unfold Spec.Loader.walk
          simp only [same, b, ite_false]
          rw [ite_eq_right fun x => c (none_.mpr x), ite_eq_right fun x => d (good.mpr x)]
  · rintro x m' ⟨-, -, -, -, -, le, -⟩
    omega
  · have e : (word m 8 - word m 6 + 1).toNat = (cursor m).last - (cursor m).at_ + 1 := by
      rw [Mem.word_eq, Mem.word_eq]
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := h
      simp only [cursor] at *
      simp only [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod]
      omega
    rw [e]
    have cur : cursor (m.put 0 2) = cursor m := by simp [cursor]
    rw [cur]
    exact ⟨h, by simp, by simp, by simp only [Mem.rounds_put]; omega, by omega, Nat.le_refl _, hx⟩

end LeanBoot.Core.Loader

/-!
# Program loader: reading the sections

The core writes the parts that the specification lists, and keeps with them what it needs of
all of them: where the last one ends, whether one holds the start of the program, and where
the table of relocations is.
-/

namespace LeanBoot.Core.Loader

open LeanBoot.Spec.Loader (Cursor Next Part Access Refusal)
open Mem (word put)
open Rows

variable {n w : UInt64} (t : Input n) {m m' : Mem w}

/-- The access that a number names. -/
def accessOf : Nat → Access
  | 1 => .data
  | 2 => .code
  | _ => .constants

/-- The part in place `i`. -/
noncomputable def partAt (m : Mem w) (i : Nat) : Part :=
  ⟨⟨(m.read (32 + 4 * i)).toNat, (m.read (32 + 4 * i + 1)).toNat⟩,
    (m.read (32 + 4 * i + 2)).toNat, (m.read (32 + 4 * i + 3)).toNat / 4,
    accessOf ((m.read (32 + 4 * i + 3)).toNat % 4)⟩

theorem partAt_same (h : ∀ j, 32 ≤ j → m'.read j = m.read j) (i : Nat) :
    partAt m' i = partAt m i := by
  unfold partAt
  rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

theorem partAt_write {i a b c d : UInt64} {h : i < slots w} (j : Nat) :
    partAt (write m i a b c d h) j = if j = i.toNat then
      ⟨⟨a.toNat, b.toNat⟩, c.toNat, d.toNat / 4, accessOf (d.toNat % 4)⟩ else partAt m j := by
  unfold partAt
  simp only [write_read]
  by_cases e : j = i.toNat
  · subst e; simp
  · simp only [ite_eq_right e]
    repeat rw [ite_eq_right (by omega)]

/-- What is asked of every part: which holds the start of the program, and which gives the
table of relocations. -/
structure Asked where
  /-- Where the program starts. -/
  entry : UInt64
  /-- The address of the table. -/
  address : UInt64
  /-- Its length. -/
  length : UInt64
  /-- They are 32-bit numbers. -/
  small : entry.toNat < 2 ^ 32 ∧ address.toNat < 2 ^ 32 ∧ length.toNat < 2 ^ 32

/-- The words hold these parts. -/
structure Read (m : Mem w) (a : Asked) (ps : List Part) : Prop where
  /-- Each is in its place. -/
  each : ∀ i, (h : i < ps.length) → partAt m i = ps[i]
  /-- Word 10 is the page after the last. -/
  stop : (m.read 10).toNat = Spec.Loader.stop ps
  /-- Word 11 says whether one holds the start. -/
  starts : m.read 11 = if ps.any (·.runs a.entry.toNat) then 1 else 0
  /-- Word 12 is the place of the table. -/
  table : (m.read 12).toNat = match Spec.Loader.place ps a.address.toNat a.length.toNat with
    | some p => p + 1
    | none => 0

/-- Numbers of a part that the format can give. -/
structure Small (p : Part) : Prop where
  /-- The place in the file. -/
  start : p.source.start < 2 ^ 32
  /-- The length there. -/
  length : p.source.length < 2 ^ 32
  /-- The first page. -/
  first : p.first ≤ 2 ^ 21
  /-- How many. -/
  pages : p.pages ≤ 2 ^ 21

/-- Words that no reading of a part changes. -/
def Kept (m m' : Mem w) : Prop := ∀ j < 32, j ≠ 0 → j ≠ 10 → j ≠ 11 → j ≠ 12 → m'.read j = m.read j

theorem Kept.trans {m'' : Mem w} (h : Kept m m') (h' : Kept m' m'') : Kept m m'' :=
  fun j a b c d e => (h' j a b c d e).trans (h j a b c d e)

theorem up_eq {x : UInt64} (h : x.toNat < 2 ^ 32) : (up x).toNat = Spec.Loader.up x.toNat := by
  simp only [up, Spec.Loader.up, UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  omega

theorem add_did (a : Asked) {ps : List Part} (r : Read m a ps) {i place held first pages access : UInt64}
    {h : i < slots w} (hi : i.toNat = ps.length) {p : Part} (s : Small p)
    (e0 : place.toNat = p.source.start) (e1 : held.toNat = p.source.length)
    (e2 : first.toNat = p.first) (e3 : pages.toNat = p.pages) (e4 : access.toNat < 4)
    (e5 : accessOf access.toNat = p.access) :
    Read (add m i place held first pages access a.entry a.address a.length h) a (ps ++ [p]) ∧
      Kept m (add m i place held first pages access a.entry a.address a.length h) ∧
      (add m i place held first pages access a.entry a.address a.length h).read 0 = m.read 0 ∧
      (add m i place held first pages access a.entry a.address a.length h).rounds = m.rounds := by
  obtain ⟨s0, s1, s2, s3⟩ := s
  obtain ⟨a0, a1, a2⟩ := a.small
  have stop_ : (first + pages).toNat = p.stop := by
    rw [UInt64.toNat_add, e2, e3, Spec.Loader.Part.stop]; omega
  have tag : (4 * pages + access).toNat = 4 * p.pages + access.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have start_ : (4096 * first).toNat = 4096 * p.first := by
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have code : access = 2 ↔ p.access = .code := by
    rw [← e5, ← UInt64.toNat_inj, show (2 : UInt64).toNat = 2 from rfl]
    have : access.toNat = 0 ∨ access.toNat = 1 ∨ access.toNat = 2 ∨ access.toNat = 3 := by omega
    rcases this with x | x | x | x <;> rw [x] <;> decide
  have runs : (access = 2 ∧ first ≤ a.entry / 4096 ∧ a.entry / 4096 < first + pages) ↔
      p.runs a.entry.toNat = true := by
    simp only [Spec.Loader.Part.runs, decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true, code,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, stop_, e2, UInt64.toNat_div,
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have gives : (4096 * first ≤ a.address ∧ a.address + a.length ≤ 4096 * first + held) ↔
      p.gives a.address.toNat a.length.toNat = true := by
    simp only [Spec.Loader.Part.gives, decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true,
      UInt64.le_iff_toNat_le, UInt64.toNat_add, start_, e1]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have found : 4096 * first ≤ a.address → (place + (a.address - 4096 * first) + 1).toNat =
      p.source.start + (a.address.toNat - 4096 * p.first) + 1 := by
    intro le
    rw [UInt64.le_iff_toNat_le, start_] at le
    have : (a.address - 4096 * first).toNat = a.address.toNat - 4096 * p.first := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, start_]; exact le), start_]
    simp only [UInt64.toNat_add, this, e0, UInt64.toNat_one]
    omega
  have three : Spec.Loader.place (ps ++ [p]) a.address.toNat a.length.toNat =
      if p.gives a.address.toNat a.length.toNat then
        some (p.source.start + (a.address.toNat - 4096 * p.first))
      else Spec.Loader.place ps a.address.toNat a.length.toNat := by
    simp only [Spec.Loader.place, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have low : ∀ j < 32, (write m i place held first (4 * pages + access) h).read j = m.read j :=
    fun j hj => write_low hj
  have high : ∀ j, 32 ≤ j → (add m i place held first pages access a.entry a.address a.length
      h).read j = (write m i place held first (4 * pages + access) h).read j := by
    intro j hj
    unfold add
    dsimp only
    have : ∀ (m : Mem w) (k v : UInt64) (hk : k.toNat < 32), (m.put k v hk).read j = m.read j :=
      fun m k v hk => by rw [Mem.read_put]; exact ite_eq_right (by omega)
    split <;> split <;> simp only [this]
  refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine (partAt_same high j).trans ((partAt_write j).trans ?_)
    simp only [List.length_append, List.length_singleton] at hj
    by_cases e : j = ps.length
    · subst e
      rw [ite_eq_left hi.symm, tag, e0, e1, e2, show (4 * p.pages + access.toNat) / 4 = p.pages by omega,
        show (4 * p.pages + access.toNat) % 4 = access.toNat by omega, e5]
      simp
    · rw [ite_eq_right (by omega), List.getElem_append_left (by omega)]
      exact r.each j (by omega)
  · have : Spec.Loader.stop (ps ++ [p]) = p.stop := by simp [Spec.Loader.stop]
    rw [this, ← stop_]
    unfold add; dsimp only
    split <;> split <;> simp
  · rw [List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    have := r.starts
    unfold add; dsimp only
    by_cases c : p.runs a.entry.toNat = true
    · rw [ite_eq_left (runs.mpr c)]
      split <;> simp [c]
    · rw [ite_eq_right fun x => c (runs.mp x)]
      rw [Bool.not_eq_true] at c
      split <;> simp [c, low, this]
  · rw [three]
    have := r.table
    unfold add; dsimp only
    by_cases c : p.gives a.address.toNat a.length.toNat = true
    · have g := gives.mpr c
      rw [ite_eq_left g, ite_eq_left c]
      simp only
      rw [← found g.1]
      simp
    · rw [ite_eq_right fun x => c (gives.mp x), ite_eq_right c, ← this]
      split <;> simp [low]
  · intro j hj h0 h10 h11 h12
    rw [← low j hj]
    unfold add; dsimp only
    split <;> split <;> simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] <;>
      simp [h10, h11, h12]
  · rw [← low 0 (by decide)]
    unfold add; dsimp only
    split <;> split <;> simp
  · unfold add; dsimp only
    split <;> split <;> rfl

/-- The number of a refusal. -/
def status : Refusal → UInt64
  | .foreign => 1
  | .malformed => 2
  | .writableCode => 3
  | .tooMany => 4

theorem section_did (a : Asked) {ps : List Part} (r : Read m a ps) {table i : Nat}
    {header x : UInt64} (hh : header.toNat = table + 40 * i) (hx : x.toNat = ps.length)
    (small : header.toNat < 2 ^ 40) (fits : ps.length < room w) (pages : (m.read 1).toNat ≤ 2 ^ 20)
    (room_ : Spec.Loader.stop ps ≤ (m.read 1).toNat) (zero : m.read 0 = 0) :
    (match Spec.Loader.part t.view table (m.read 1).toNat i (Spec.Loader.stop ps) with
      | .ok p => Read (section_ t header x a.entry a.address a.length m) a (ps ++ [p]) ∧
          (section_ t header x a.entry a.address a.length m).read 0 = 0
      | .error e => (section_ t header x a.entry a.address a.length m).read 0 = status e) ∧
    Kept m (section_ t header x a.entry a.address a.length m) ∧
    (section_ t header x a.entry a.address a.length m).rounds = m.rounds := by
  have off : ∀ k : UInt64, k.toNat < 64 → (header + k).toNat = table + 40 * i + k.toNat := by
    intro k hk; rw [UInt64.toNat_add, hh]; omega
  have num : ∀ k : UInt64, k.toNat < 64 → (load t (header + k)).toNat =
      t.view.little (table + 40 * i + k.toNat) 4 := by
    intro k hk
    have := off k hk
    rw [load_eq t _ (by omega), this]
  have lt := fun k => little_lt t.view 4 k
  have n0 := num 8 (by decide)
  have n1 := num 12 (by decide)
  have n2 := num 16 (by decide)
  have n3 := num 20 (by decide)
  have n4 := num 36 (by decide)
  have b0 := lt (table + 40 * i + 8)
  have b1 := lt (table + 40 * i + 12)
  have b2 := lt (table + 40 * i + 16)
  have b3 := lt (table + 40 * i + 20)
  have b4 := lt (table + 40 * i + 36)
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at n0 n1 n2 n3 n4 b0 b1 b2 b3 b4
  have put0 : ∀ v : UInt64, Kept m (put m 0 v) := fun v j hj h0 _ _ _ => by
    rw [Mem.read_put]; exact ite_eq_right h0
  have c : x < slots w := by rw [slot_lt m, hx]; exact fits
  have ten : word m 10 = m.read 10 := Mem.word_eq ..
  have one : word m 1 = m.read 1 := Mem.word_eq ..
  unfold section_ Spec.Loader.part
  rw [dite_eq_left c]
  dsimp only
  rw [ten, one]
  generalize load t (header + 8) = stated at n0
  generalize load t (header + 12) = at_ at n1
  generalize load t (header + 16) = raw at n2
  generalize load t (header + 20) = place at n3
  generalize load t (header + 36) = flags at n4
  rw [← n0, ← n1, ← n2, ← n3, ← n4]
  rw [← n0] at b0
  rw [← n1] at b1
  rw [← n2] at b2
  rw [← n3] at b3
  rw [← n4] at b4
  have hs : (if stated = 0 then raw else stated).toNat =
      if stated.toNat = 0 then raw.toNat else stated.toNat := by
    by_cases e : stated = 0
    · subst e; simp
    · rw [ite_eq_right e, ite_eq_right fun x => e (UInt64.toNat_inj.mp (x.trans rfl))]
  have hs' : (if stated = 0 then raw else stated).toNat < 4294967296 := by
    rw [hs]; split <;> assumption
  rw [← hs]
  generalize (if stated = 0 then raw else stated) = size at hs'
  have z : size = 0 ↔ size.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  have hg : (if raw ≤ size then raw else size).toNat = min raw.toNat size.toNat := by
    by_cases e : raw ≤ size
    · rw [ite_eq_left e]; rw [UInt64.le_iff_toNat_le] at e; omega
    · rw [ite_eq_right e]; rw [UInt64.le_iff_toNat_le] at e; omega
  rw [← hg]
  have hg' : (if raw ≤ size then raw else size).toNat < 4294967296 := by omega
  generalize (if raw ≤ size then raw else size) = held at hg'
  have zg : held = 0 ↔ held.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  have fw : flags / 2147483648 % 2 = 1 ↔ flags.toNat / 2 ^ 31 % 2 = 1 := by
    rw [← UInt64.toNat_inj]
    simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have fx : flags / 536870912 % 2 = 1 ↔ flags.toNat / 2 ^ 29 % 2 = 1 := by
    rw [← UInt64.toNat_inj]
    simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have hu := up_eq hs'
  have hu' : (up size).toNat ≤ 2 ^ 20 := by rw [hu, Spec.Loader.up]; omega
  have ha : (at_ / 4096).toNat = at_.toNat / 4096 := by simp
  have sum : (at_ / 4096 + up size).toNat = at_.toNat / 4096 + Spec.Loader.up size.toNat := by
    rw [UInt64.toNat_add, ha, hu]; omega
  have psum : (place + held).toNat = place.toNat + held.toNat := by
    rw [UInt64.toNat_add]; omega
  have hst := r.stop
  by_cases s0 : size.toNat = 0
  · rw [ite_eq_left (z.mpr s0), ite_eq_left s0]
    have := add_did (h := c) a r (place := 0) (held := 0) (first := m.read 10) (pages := 0)
      (access := 0) hx (p := ⟨⟨0, 0⟩, Spec.Loader.stop ps, 0, .constants⟩)
      ⟨by simp, by simp, by simp only; omega, by simp⟩ rfl rfl hst rfl (by decide) rfl
    exact ⟨⟨this.1, this.2.2.1.trans zero⟩, this.2.1, this.2.2.2⟩
  · rw [ite_eq_right fun x => s0 (z.mp x), ite_eq_right s0]
    by_cases wx : flags / 2147483648 % 2 = 1 ∧ flags / 536870912 % 2 = 1
    · rw [ite_eq_left wx, ite_eq_left ⟨fw.mp wx.1, fx.mp wx.2⟩]
      exact ⟨by simp [status], put0 _, rfl⟩
    · rw [ite_eq_right wx, ite_eq_right fun x => wx ⟨fw.mpr x.1, fx.mpr x.2⟩]
      have cond : (at_ % 4096 = 0 ∧ m.read 10 ≤ at_ / 4096 ∧ at_ / 4096 + up size ≤ m.read 1 ∧
          (held = 0 ∨ place + held ≤ n)) ↔
          (at_.toNat % 4096 = 0 ∧ Spec.Loader.stop ps ≤ at_.toNat / 4096 ∧
            at_.toNat / 4096 + Spec.Loader.up size.toNat ≤ (m.read 1).toNat ∧
            (held.toNat = 0 ∨ place.toNat + held.toNat ≤ t.view.size)) := by
        rw [← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le,
          UInt64.le_iff_toNat_le, sum, psum, ha, hst, zg]
        simp only [UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        exact Iff.rfl
      by_cases ok : at_ % 4096 = 0 ∧ m.read 10 ≤ at_ / 4096 ∧ at_ / 4096 + up size ≤ m.read 1 ∧
          (held = 0 ∨ place + held ≤ n)
      · rw [ite_eq_left ok, ite_eq_left (cond.mp ok)]
        have ok' := (cond.mp ok).2.2.1
        have := add_did (h := c) a r (place := if held = 0 then 0 else place) (held := held)
          (first := at_ / 4096) (pages := up size)
          (access := if flags / 2147483648 % 2 = 1 then 1
            else if flags / 536870912 % 2 = 1 then 2 else 0) hx
          (p := ⟨if held.toNat = 0 then ⟨0, 0⟩ else ⟨place.toNat, held.toNat⟩, at_.toNat / 4096,
            Spec.Loader.up size.toNat, if flags.toNat / 2 ^ 31 % 2 = 1 then .data
              else if flags.toNat / 2 ^ 29 % 2 = 1 then .code else .constants⟩)
          ⟨by simp only; split <;> simp <;> omega, by simp only; split <;> simp <;> omega,
            by simp only; omega, by simp only; omega⟩
          (by simp only [zg]; split <;> simp)
          (by simp only; split <;> simp_all)
          ha hu (by simp only [fw, fx]; split <;> (try split) <;> decide)
          (by simp only [fw, fx]; split <;> (try split) <;> rfl)
        exact ⟨⟨this.1, this.2.2.1.trans zero⟩, this.2.1, this.2.2.2⟩
      · rw [ite_eq_right ok, ite_eq_right fun x => ok (cond.mpr x)]
        exact ⟨by simp [status], put0 _, rfl⟩

end LeanBoot.Core.Loader

/-!
# Program loader: opening a file

The headers of the file, the loop over its sections and the last checks. Together the words
hold what `opened` in the specification says.
-/

namespace LeanBoot.Core.Loader

open LeanBoot.Spec.Loader (Cursor Next Part Program Refusal)
open Mem (word put)
open Rows

variable {n w : UInt64} (t : Input n) {m m' : Mem w}

/-- What the words say after the sections. -/
def Listed (m : Mem w) (a : Asked) : Except Refusal (List Part) → Prop
  | .ok ps => Read m a ps ∧ m.read 0 = 0
  | .error why => m.read 0 = status why

theorem status_ne (why : Refusal) : status why ≠ 0 := by cases why <;> decide

theorem sections_did (a : Asked) {table count headers : UInt64}
    (small : table.toNat < 2 ^ 34) (few : count.toNat < 65536)
    (fits : count.toNat + 1 ≤ room w) (pages : (m.read 1).toNat ≤ 2 ^ 20)
    (h0 : headers.toNat ≤ t.view.size) (h1 : Spec.Loader.up headers.toNat ≤ (m.read 1).toNat)
    (start : Listed m a (Spec.Loader.parts t.view headers.toNat table.toNat (m.read 1).toNat 0)) :
    Listed (sections t table count a.entry a.address a.length m) a
        (Spec.Loader.parts t.view headers.toNat table.toNat (m.read 1).toNat count.toNat) ∧
      Kept m (sections t table count a.entry a.address a.length m) ∧
      (sections t table count a.entry a.address a.length m).rounds ≤ m.rounds + count.toNat := by
  unfold sections
  refine loop_rule (P := fun left x m' => x.toNat + left = count.toNat ∧ Kept m m' ∧
      m'.rounds + left ≤ m.rounds + count.toNat ∧ ∃ ps,
        Spec.Loader.parts t.view headers.toNat table.toNat (m.read 1).toNat x.toNat = .ok ps ∧
          Read m' a ps ∧ m'.read 0 = 0)
    (Q := fun m' => Listed m' a
        (Spec.Loader.parts t.view headers.toNat table.toNat (m.read 1).toNat count.toNat) ∧
      Kept m m' ∧ m'.rounds ≤ m.rounds + count.toNat) ?_ ?_ ?_
  · rintro left x m' ⟨hx, k, r, ps, e, read, z⟩
    have x1 : (x + 1).toNat = x.toNat + 1 := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have hh : (table + 40 * x).toNat = table.toNat + 40 * x.toNat := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod]
      omega
    have one : m'.tick.read 1 = m.read 1 := k 1 (by decide) (by decide) (by decide) (by decide)
      (by decide)
    obtain ⟨len, laid⟩ := Spec.Loader.parts_ok h0 h1 e
    have read' : Read m'.tick a ps := ⟨read.each, read.stop, read.starts, read.table⟩
    obtain ⟨d, kept, rounds⟩ := section_did (m := m'.tick) t a read' (x := x + 1) hh (by omega)
      (by omega) (by omega) (by rw [one]; exact pages) (by rw [one]; exact laid.fits) z
    rw [one] at d
    dsimp only
    generalize section_ t (table + 40 * x) (x + 1) a.entry a.address a.length m'.tick = m1
      at d kept rounds
    have k1 : Kept m m1 := k.trans (m' := m') kept
    have r1 : m1.rounds = m'.rounds + 1 := rounds.trans (Mem.rounds_tick _)
    have zero : word m1 0 = m1.read 0 := Mem.word_eq ..
    have step : Spec.Loader.parts t.view headers.toNat table.toNat (m.read 1).toNat (x.toNat + 1) =
        (Spec.Loader.part t.view table.toNat (m.read 1).toNat x.toNat (Spec.Loader.stop ps)).map
          (fun p => ps ++ [p]) := by
      rw [Spec.Loader.parts, e]
      simp only [bind, Except.bind]
      cases Spec.Loader.part t.view table.toNat (m.read 1).toNat x.toNat (Spec.Loader.stop ps) <;> rfl
    rw [zero]
    split at d
    · next p ep =>
      rw [ep] at step
      rw [ite_eq_left d.2]
      exact ⟨by omega, k1, by omega, _, by rw [x1]; exact step, d⟩
    · next why ep =>
      rw [ep] at step
      rw [ite_eq_right (d ▸ status_ne why)]
      refine ⟨?_, k1, by omega⟩
      rw [Spec.Loader.parts_error (why := why) step (by omega)]
      exact d
  · rintro x m' ⟨hx, k, r, ps, e, read, z⟩
    rw [show count.toNat = x.toNat by omega, e]
    exact ⟨⟨read, z⟩, k, by omega⟩
  · exact ⟨by simp, fun _ _ _ _ _ _ => rfl, Nat.le_refl _, _, rfl, start⟩

/-- The refusal that a number names. -/
def refusal : Nat → Refusal
  | 1 => .foreign
  | 2 => .malformed
  | 3 => .writableCode
  | _ => .tooMany

/-- What the caller reads in the words after opening. -/
noncomputable def outcome (m : Mem w) : Except Refusal Program :=
  if m.read 0 = 0 then
    .ok ⟨(m.read 1).toNat, (m.read 2).toNat, (m.read 3).toNat, (m.read 4).toNat,
      (m.read 14).toNat, (List.range (m.read 5).toNat).map (partAt m), cursor m⟩
  else .error (refusal (m.read 0).toNat)

/-- What opening a file does. -/
structure Opened (m m' : Mem w) (size : Nat) (x : Except Refusal Program) : Prop where
  /-- The answer is there. -/
  right : outcome m' = x
  /-- The table of relocations can be walked. -/
  sane : Sane size (cursor m')
  /-- A refused file has none. -/
  none_ : m'.read 0 ≠ 0 → cursor m' = ⟨0, 0, 0, 0⟩
  /-- Pages are few. -/
  few : (m'.read 1).toNat ≤ 2 ^ 20
  /-- A round for each section. -/
  rounds : m'.rounds ≤ m.rounds + room w

theorem Sane.zero (size : Nat) : Sane size ⟨0, 0, 0, 0⟩ :=
  ⟨Nat.le_refl _, Nat.le_refl _, rfl, Nat.zero_le _, by decide, by decide⟩

theorem outcome_error {why : Refusal} (h : m.read 0 = status why) : outcome m = .error why := by
  unfold outcome
  rw [h, ite_eq_right (status_ne why)]
  cases why <;> rfl

theorem refused {size : Nat} {why : Refusal} {v : UInt64} (hv : v = status why)
    (c : cursor m = ⟨0, 0, 0, 0⟩) (few : (m.read 1).toNat ≤ 2 ^ 20) {m0 : Mem w}
    (r : m.rounds ≤ m0.rounds + room w) : Opened m0 (m.put 0 v) size (.error why) := by
  have c' : cursor (m.put 0 v) = ⟨0, 0, 0, 0⟩ := by rw [← c]; simp [cursor]
  exact ⟨outcome_error (by simp [hv]), c' ▸ Sane.zero _, fun _ => c', by simpa using few, r⟩

theorem Read.all {a : Asked} {ps : List Part} (r : Read m a ps) :
    (List.range ps.length).map (partAt m) = ps := by
  refine List.ext_getElem (by simp) fun i h h' => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact r.each i h'

/-- How the specification ends, once it has the parts. -/
def ended (a : Asked) (pages base subsystem align : Nat) (x : Except Refusal (List Part)) :
    Except Refusal Program := do
  let parts ← x
  if a.entry.toNat % 4 = 0 ∧ parts.any (·.runs a.entry.toNat) then
    let relocations ← Spec.Loader.table parts a.address.toNat a.length.toNat
    .ok ⟨pages, a.entry.toNat, base, subsystem, align, parts, relocations⟩
  else .error .malformed

theorem settle_did (a : Asked) {count : UInt64} {size pages : Nat} {m0 : Mem w}
    {x : Except Refusal (List Part)} (h : Listed m a x)
    (good : ∀ ps, x = .ok ps → ps.length = count.toNat + 1 ∧ Spec.Loader.Laid size pages ps)
    (few : count.toNat < 65536) (c : cursor m = ⟨0, 0, 0, 0⟩) (p : (m.read 1).toNat ≤ 2 ^ 20)
    (e : m.read 2 = a.entry) (r : m.rounds ≤ m0.rounds + room w) :
    Opened m0 (settle m count a.entry a.length) size
      (ended a (m.read 1).toNat (m.read 3).toNat (m.read 4).toNat (m.read 14).toNat x) := by
  have zero : word m 0 = m.read 0 := Mem.word_eq ..
  have eleven : word m 11 = m.read 11 := Mem.word_eq ..
  unfold settle
  rw [zero, eleven]
  cases x with
  | error why =>
    have h : m.read 0 = status why := h
    rw [ite_eq_right (h ▸ status_ne why)]
    exact ⟨outcome_error h, c ▸ Sane.zero _, fun _ => c, p, r⟩
  | ok ps =>
    obtain ⟨read, z⟩ := h
    obtain ⟨len, laid⟩ := good ps rfl
    rw [ite_eq_left z]
    have four : a.entry % 4 = 0 ↔ a.entry.toNat % 4 = 0 := by
      rw [← UInt64.toNat_inj]
      simp only [UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have starts : m.read 11 = 1 ↔ ps.any (·.runs a.entry.toNat) = true := by
      rw [read.starts]
      by_cases y : ps.any (·.runs a.entry.toNat) = true
      · simp [y]
      · simp [y]
    simp only [ended, bind, Except.bind]
    have both : (a.entry % 4 = 0 ∧ m.read 11 = 1) ↔
        (a.entry.toNat % 4 = 0 ∧ ps.any (·.runs a.entry.toNat) = true) := and_congr four starts
    by_cases ok : a.entry % 4 = 0 ∧ m.read 11 = 1
    · rw [ite_eq_left ok, ite_eq_left (both.mp ok)]
      have c1 : (count + 1).toNat = ps.length := by
        rw [len]
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
      have twelve : word (put m 5 (count + 1)) 12 = m.read 12 := by simp
      have cur : cursor (put m 5 (count + 1)) = ⟨0, 0, 0, 0⟩ := by rw [← c]; simp [cursor]
      rw [twelve]
      have parts_ : ∀ m' : Mem w, (∀ j, 32 ≤ j → m'.read j = m.read j) →
          (List.range ps.length).map (partAt m') = ps := by
        intro m' same
        rw [show partAt m' = partAt m from funext (partAt_same same)]
        exact read.all
      by_cases l : a.length = 0
      · rw [ite_eq_left l]
        have l' : a.length.toNat = 0 := by rw [l]; rfl
        simp only [Spec.Loader.table, ite_eq_left l']
        refine ⟨?_, cur ▸ Sane.zero _, fun _ => cur, by simpa using p, r⟩
        unfold outcome
        rw [ite_eq_left (by simpa using z), cur]
        simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          Nat.reduceEqDiff, ite_false, ite_true]
        rw [c1, parts_ _ fun j hj => by rw [Mem.read_put]; exact ite_eq_right (by
          simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega), e]
      · rw [ite_eq_right l]
        have l' : a.length.toNat ≠ 0 := fun x => l (UInt64.toNat_inj.mp (x.trans rfl))
        simp only [Spec.Loader.table, ite_eq_right l']
        have t12 := read.table
        cases pl : Spec.Loader.place ps a.address.toNat a.length.toNat with
        | none =>
          rw [pl] at t12
          rw [ite_eq_left (UInt64.toNat_inj.mp (t12.trans rfl))]
          exact refused (why := .malformed) rfl cur (by simpa using p) r
        | some at_ =>
          rw [pl] at t12
          have t12 : (m.read 12).toNat = at_ + 1 := t12
          have ne : m.read 12 ≠ 0 := fun x => by rw [x] at t12; simp at t12
          rw [ite_eq_right ne]
          obtain ⟨s1, s2, s3⟩ := a.small
          obtain ⟨p1, p2⟩ := Spec.Loader.place_ok
            (fun q hq => ⟨(laid.each q hq).1, (laid.each q hq).2.1⟩) pl
          have less : (m.read 12 - 1).toNat = at_ := by
            rw [UInt64.toNat_sub_of_le _ _ (by
              rw [UInt64.le_iff_toNat_le, t12]; simp), t12]; simp
          have sum : (m.read 12 - 1 + a.length).toNat = at_ + a.length.toNat := by
            rw [UInt64.toNat_add, less]; omega
          have nine : (m.read 9).toNat = 0 := congrArg Cursor.page c
          have cur : cursor (put (put (put (put m 5 (count + 1)) 6 (m.read 12 - 1)) 7
              (m.read 12 - 1)) 8 (m.read 12 - 1 + a.length)) =
              ⟨at_, at_, at_ + a.length.toNat, 0⟩ := by simp [cursor, less, sum, nine]
          refine ⟨?_, cur ▸ ⟨Nat.le_refl _, Nat.le_add_right .., by simp, p1, by
            simp only; omega, by simp⟩, fun x => absurd (by simpa using z) x, by simpa using p, r⟩
          unfold outcome
          rw [ite_eq_left (by simpa using z), cur]
          simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
            Nat.reduceEqDiff, ite_false, ite_true]
          rw [c1, parts_ _ fun j hj => by
            simp only [Mem.read_put, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
            repeat rw [ite_eq_right (by omega)], e]
    · rw [ite_eq_right ok, ite_eq_right fun x => ok (both.mpr x)]
      exact refused (why := .malformed) rfl c p r

theorem clear_did (m : Mem w) : cursor (clear m) = ⟨0, 0, 0, 0⟩ ∧ (clear m).read 0 = 0 ∧
    (clear m).read 1 = 0 ∧ (clear m).read 10 = 0 ∧ (clear m).read 11 = 0 ∧ (clear m).read 12 = 0 ∧
    (clear m).rounds = m.rounds := by
  refine ⟨by simp [cursor, clear], ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> simp [clear]

theorem body_did {optional table count size headers : UInt64} (m0 : Mem w)
    (ho : optional.toNat < 2 ^ 33) (small : table.toNat < 2 ^ 34) (few : count.toNat < 65536)
    (hz : size.toNat < 2 ^ 32) (hh : headers.toNat < 2 ^ 32) (fits : count.toNat + 1 ≤ room w)
    (h0 : headers.toNat ≤ t.view.size)
    (h1 : Spec.Loader.up headers.toNat ≤ Spec.Loader.up size.toNat)
    (c : cursor m = ⟨0, 0, 0, 0⟩) (z : m.read 0 = 0) (z10 : m.read 10 = 0) (z11 : m.read 11 = 0) (z12 : m.read 12 = 0)
    (r : m.rounds = m0.rounds) :
    Opened m0 (body t optional table count size headers m) t.view.size (do
      let parts ← Spec.Loader.parts t.view headers.toNat table.toNat
        (Spec.Loader.up size.toNat) count.toNat
      if t.view.little (optional.toNat + 16) 4 % 4 = 0 ∧
          parts.any (·.runs (t.view.little (optional.toNat + 16) 4)) then
        let relocations ← Spec.Loader.table parts
          (if 5 < t.view.little (optional.toNat + 108) 4 then
            t.view.little (optional.toNat + 152) 4 else 0)
          (if 5 < t.view.little (optional.toNat + 108) 4 then
            t.view.little (optional.toNat + 156) 4 else 0)
        .ok ⟨Spec.Loader.up size.toNat, t.view.little (optional.toNat + 16) 4,
          t.view.little (optional.toNat + 24) 4 +
            2 ^ 32 * t.view.little (optional.toNat + 28) 4,
          t.view.little (optional.toNat + 68) 2,
          Spec.Loader.up (t.view.little (optional.toNat + 32) 4), parts, relocations⟩
      else .error .malformed) := by
  have off : ∀ k : UInt64, k.toNat < 256 → (optional + k).toNat = optional.toNat + k.toNat := by
    intro k hk; rw [UInt64.toNat_add]; omega
  have num : ∀ k : UInt64, k.toNat < 256 → (load t (optional + k)).toNat =
      t.view.little (optional.toNat + k.toNat) 4 ∧ (load t (optional + k)).toNat < 2 ^ 32 := by
    intro k hk
    have := off k hk
    rw [load_eq t _ (by omega), this]
    exact ⟨rfl, little_lt _ 4 _⟩
  have n16 := num 16 (by decide)
  have n24 := num 24 (by decide)
  have n28 := num 28 (by decide)
  have n32 := num 32 (by decide)
  have n108 := num 108 (by decide)
  have n152 := num 152 (by decide)
  have n156 := num 156 (by decide)
  have o68 := off 68 (by decide)
  have n68 := half_eq t (optional + 68) (by rw [o68]; simp; omega)
  rw [o68] at n68
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at n16 n24 n28 n32 n108 n152 n156 n68
  have slot0 : 0 < slots w := by rw [slot_lt m]; simp; omega
  unfold body
  rw [dite_eq_left slot0]
  dsimp only
  generalize load t (optional + 16) = entry at n16
  generalize load t (optional + 24) = low at n24
  generalize load t (optional + 28) = high at n28
  generalize load t (optional + 32) = align at n32
  generalize load t (optional + 108) = many at n108
  generalize load t (optional + 152) = address at n152
  generalize load t (optional + 156) = length at n156
  generalize t.half (optional + 68) = subsystem at n68
  rw [← n16.1, ← n24.1, ← n28.1, ← n32.1, ← n108.1, ← n152.1, ← n156.1, ← n68]
  have five : (5 < many) ↔ 5 < many.toNat := by
    rw [UInt64.lt_iff_toNat_lt]; exact Iff.rfl
  have ea : (if 5 < many.toNat then address.toNat else 0) =
      (if 5 < many then address else 0).toNat := by
    simp only [five]; split <;> rfl
  have el : (if 5 < many.toNat then length.toNat else 0) =
      (if 5 < many then length else 0).toNat := by
    simp only [five]; split <;> rfl
  rw [ea, el]
  have a1 : (if 5 < many then address else 0).toNat < 2 ^ 32 := by
    split; exact n152.2; decide
  have a2 : (if 5 < many then length else 0).toNat < 2 ^ 32 := by
    split; exact n156.2; decide
  generalize (if 5 < many then address else 0) = address at a1
  generalize (if 5 < many then length else 0) = length at a2
  let a : Asked := ⟨entry, address, length, n16.2, a1, a2⟩
  have hu := up_eq hz
  have hu' := up_eq hh
  have hu2 := up_eq n32.2
  have b : (low + 4294967296 * high).toNat = low.toNat + 2 ^ 32 * high.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    omega
  rw [← b, ← hu, ← hu2]
  rw [← hu] at h1
  have most : (up size).toNat ≤ 2 ^ 20 := by rw [hu, Spec.Loader.up]; omega
  generalize hm : put (put (put (put (put m 1 (up size)) 2 entry) 3 (low + 4294967296 * high)) 4
    subsystem) 14 (up align) = m1
  have k1 : m1.read 1 = up size := by simp [← hm]
  have k2 : m1.read 2 = entry := by simp [← hm]
  have k3 : m1.read 3 = low + 4294967296 * high := by simp [← hm]
  have k4 : m1.read 4 = subsystem := by simp [← hm]
  have k14 : m1.read 14 = up align := by simp [← hm]
  have k0 : m1.read 0 = 0 := by simpa [← hm] using z
  have c1 : cursor m1 = ⟨0, 0, 0, 0⟩ := by rw [← c]; simp [← hm, cursor]
  have r1 : m1.rounds = m0.rounds := by rw [← hm]; exact r
  obtain ⟨read, kept, zero, rounds⟩ := add_did (h := slot0) (m := m1) a (ps := [])
    ⟨fun i h => absurd h (Nat.not_lt_zero i), by simp [Spec.Loader.stop, ← hm, z10],
      by simpa [← hm] using z11, by simp [← hm, z12, Spec.Loader.place]⟩
    (i := 0) (place := 0) (held := headers) (first := 0) (pages := up headers) (access := 0) rfl
    (p := ⟨⟨0, headers.toNat⟩, 0, Spec.Loader.up headers.toNat, .constants⟩)
    ⟨by simp, hh, by simp, by simp only [Spec.Loader.up]; omega⟩ rfl rfl rfl hu' (by decide) rfl
  generalize add m1 0 0 headers 0 (up headers) 0 a.entry a.address a.length slot0 = m2
    at read kept zero rounds
  have p2 : m2.read 1 = up size := (kept 1 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans k1
  obtain ⟨listed, kept', rounds'⟩ := sections_did (m := m2) t a (table := table) (count := count)
    (headers := headers) small few fits (by rw [p2]; exact most) h0 (by rw [p2]; exact h1)
    ⟨read, zero.trans k0⟩
  have good := fun ps => Spec.Loader.parts_ok (file := t.view) (headers := headers.toNat)
    (at0 := table.toNat) (pages := (m2.read 1).toNat) h0 (by rw [p2]; exact h1)
    (count := count.toNat) (ps := ps)
  have k := kept.trans kept'
  generalize sections t table count a.entry a.address a.length m2 = m3 at listed kept' rounds' k
  have q : ∀ j < 32, j ≠ 0 → j ≠ 10 → j ≠ 11 → j ≠ 12 → m3.read j = m1.read j := k
  have q1 := q 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := q 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have q3 := q 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have q4 := q 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have q14 := q 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have c3 : cursor m3 = ⟨0, 0, 0, 0⟩ := by
    rw [← c1]
    unfold cursor
    rw [q 6 (by decide) (by decide) (by decide) (by decide) (by decide),
      q 7 (by decide) (by decide) (by decide) (by decide) (by decide),
      q 8 (by decide) (by decide) (by decide) (by decide) (by decide),
      q 9 (by decide) (by decide) (by decide) (by decide) (by decide)]
  have := settle_did (m0 := m0) a listed good few c3 (by rw [q1, k1]; exact most) (q2.trans k2)
    (by omega)
  rw [q1, q3, q4, q14, k1, k3, k4, k14, p2] at this
  exact this

theorem open_did (m : Mem w) : Opened m (openProgram t m) t.view.size
    (Spec.Loader.opened (room w) t.view) := by
  obtain ⟨c, z, z1, z10, z11, z12, r⟩ := clear_did m
  unfold openProgram Spec.Loader.opened
  dsimp only
  have s60 := load_eq t 60 (by decide)
  have l60 := load_lt t 60 (by decide)
  generalize load t 60 = signature at s60 l60
  have p4 : (signature + 4).toNat = signature.toNat + 4 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have p6 : (signature + 6).toNat = signature.toNat + 6 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have p20 : (signature + 20).toNat = signature.toNat + 20 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have p22 : (signature + 22).toNat = signature.toNat + 22 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have p24 : (signature + 24).toNat = signature.toNat + 24 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have h0 := half_eq t 0 (by decide)
  have hs := load_eq t signature (by omega)
  have h4 := half_eq t (signature + 4) (by omega)
  have h6 := half_eq t (signature + 6) (by omega)
  have h20 := half_eq t (signature + 20) (by omega)
  have h22 := half_eq t (signature + 22) (by omega)
  have l6 := half_lt t (signature + 6) (by omega)
  have l20 := half_lt t (signature + 20) (by omega)
  rw [show (60 : UInt64).toNat = 0x3c from rfl] at s60
  rw [show (0 : UInt64).toNat = 0 from rfl] at h0
  rw [p4] at h4
  rw [p6] at h6
  rw [p20] at h20
  rw [p22] at h22
  rw [← s60, ← p24]
  have lo : (signature + 24).toNat < 2 ^ 32 + 24 := by omega
  generalize signature + 24 = optional at lo
  have o56 : (optional + 56).toNat = optional.toNat + 56 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have o60 : (optional + 60).toNat = optional.toNat + 60 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have o68 : (optional + 68).toNat = optional.toNat + 68 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have o108 : (optional + 108).toNat = optional.toNat + 108 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have ho := half_eq t optional (by omega)
  have h56 := load_eq t (optional + 56) (by omega)
  have h60 := load_eq t (optional + 60) (by omega)
  have h68 := half_eq t (optional + 68) (by omega)
  have h108 := load_eq t (optional + 108) (by omega)
  have l56 := load_lt t (optional + 56) (by omega)
  have l60 := load_lt t (optional + 60) (by omega)
  rw [o56] at h56
  rw [o60] at h60
  rw [o68] at h68
  rw [o108] at h108
  generalize load t (optional + 56) = size at h56 l56
  generalize load t (optional + 60) = headers at h60 l60
  generalize t.half (optional + 68) = subsystem at h68
  generalize load t (optional + 108) = many at h108
  generalize t.half (signature + 6) = count at h6 l6
  generalize t.half (signature + 20) = optionalSize at h20 l20
  generalize t.half (signature + 22) = flags at h22
  generalize t.half (signature + 4) = machine at h4
  generalize t.half optional = magic at ho
  generalize load t signature = pe at hs
  generalize t.half 0 = mz at h0
  have lt : (optional + optionalSize).toNat = optional.toNat + optionalSize.toNat := by
    rw [UInt64.toNat_add]; omega
  have ls : (optional + optionalSize + 40 * count).toNat =
      optional.toNat + optionalSize.toNat + 40 * count.toNat := by
    rw [UInt64.toNat_add, lt]
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have foreign : (mz ≠ 0x5a4d ∨ pe ≠ 0x4550 ∨ machine ≠ 0xaa64 ∨ magic ≠ 0x20b ∨ flags % 2 = 1 ∨
      (subsystem ≠ 10 ∧ subsystem ≠ 11)) ↔ (mz.toNat ≠ 0x5a4d ∨ pe.toNat ≠ 0x4550 ∨
      machine.toNat ≠ 0xaa64 ∨ magic.toNat ≠ 0x20b ∨ flags.toNat % 2 = 1 ∨
      (subsystem.toNat ≠ 10 ∧ subsystem.toNat ≠ 11)) := by
    simp only [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
  have malformed : (optionalSize < 112 ∨ (5 < many ∧ optionalSize < 160) ∨
      headers < optional + optionalSize + 40 * count ∨ n < headers ∨ up size < up headers) ↔
      (optionalSize.toNat < 112 ∨ (5 < many.toNat ∧ optionalSize.toNat < 160) ∨
      headers.toNat < optional.toNat + optionalSize.toNat + 40 * count.toNat ∨
      t.view.size < headers.toNat ∨
      Spec.Loader.up size.toNat < Spec.Loader.up headers.toNat) := by
    simp only [UInt64.lt_iff_toNat_lt, ls, up_eq l56, up_eq l60]
    exact Iff.rfl
  have over : slots w < count + 1 ↔ room w < count.toNat + 1 := by
    rw [UInt64.lt_iff_toNat_lt, slots_eq m]
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [← h0, ← hs, ← h4, ← h6, ← h20, ← h22, ← ho, ← h56, ← h60, ← h68, ← h108]
  by_cases c0 : mz ≠ 0x5a4d ∨ pe ≠ 0x4550 ∨ machine ≠ 0xaa64 ∨ magic ≠ 0x20b ∨ flags % 2 = 1 ∨
      (subsystem ≠ 10 ∧ subsystem ≠ 11)
  · rw [ite_eq_left c0, ite_eq_left (foreign.mp c0)]
    exact refused (why := .foreign) rfl c (by simp [z1]) (by omega)
  rw [ite_eq_right c0, ite_eq_right fun x => c0 (foreign.mpr x)]
  by_cases c1 : optionalSize < 112 ∨ (5 < many ∧ optionalSize < 160) ∨
      headers < optional + optionalSize + 40 * count ∨ n < headers ∨ up size < up headers
  · rw [ite_eq_left c1, ite_eq_left (malformed.mp c1)]
    exact refused (why := .malformed) rfl c (by simp [z1]) (by omega)
  rw [ite_eq_right c1, ite_eq_right fun x => c1 (malformed.mpr x)]
  have ok := (not_congr malformed).mp c1
  simp only [not_or, Nat.not_lt] at ok
  by_cases c2 : slots w < count + 1
  · rw [ite_eq_left c2, ite_eq_left (over.mp c2)]
    exact refused (why := .tooMany) rfl c (by simp [z1]) (by omega)
  rw [ite_eq_right c2, ite_eq_right fun x => c2 (over.mpr x)]
  have fits := (not_congr over).mp c2
  have := body_did t (m := clear m) (optional := optional) (table := optional + optionalSize)
    (count := count) (size := size) (headers := headers) m (by omega) (by omega) l6 l56 l60
    (by omega) ok.2.2.2.1 ok.2.2.2.2 c z z10 z11 z12 r
  rw [lt, ← h68, ← h108] at this
  exact this

end LeanBoot.Core.Loader

/-!
# Program loader: the linked calls

`opener` and `goer` are the two linked calls beside their specification.
-/

namespace LeanBoot.Core.Loader

open LeanBoot.Spec.Loader (Cursor Next Part Program Refusal steps)
open LeanBoot.Core.DeviceTree (bytes input input_view)
open Rows

/-- How much memory the caller hands over. -/
structure Sizes where
  /-- The bytes of the file. -/
  file : UInt64
  /-- The words for the answer. -/
  words : UInt64
  /-- There are 32 or more. -/
  enough : 32 ≤ words.toNat

/-- The words as the caller left them: anything at all. -/
def Sizes.mem (s : Sizes) (earlier : Nat → UInt64) : Mem s.words :=
  .holding (Array.ofFn fun i : Fin s.words.toNat => earlier i) (by simp) s.enough

/-- The linked call `lean_boot_loader_open` beside its specification. Its input is the file
and what the words held before. -/
noncomputable def opener :
    LeanBoot.Core Sizes ((Nat → UInt8) × (Nat → UInt64)) (Except Refusal Program) where
  specification s i := Spec.Loader.opened (room s.words) (bytes s.file.toNat i.1)
  running s i := outcome (openCall s.file s.words (input s.file i.1) (s.mem i.2))
  rounds s i := (openCall s.file s.words (input s.file i.1) (s.mem i.2)).rounds
  budget s := room s.words

/-- The words after a file is opened and `calls` more words to relocate are asked for. -/
def after (s : Sizes) (t : Input s.file) (m : Mem s.words) : (calls : Nat) → Mem s.words
  | 0 => openCall s.file s.words t m
  | calls + 1 => nextCall s.file s.words t (after s t m calls)

/-- The linked call `lean_boot_loader_next` beside its specification. Its input is the file,
what the words held before it was opened, and how many calls were made since. After a refused
file there is nothing to relocate. -/
noncomputable def goer :
    LeanBoot.Core Sizes (((Nat → UInt8) × (Nat → UInt64)) × Nat) Next where
  specification s i :=
    match Spec.Loader.opened (room s.words) (bytes s.file.toNat i.1.1) with
    | .ok p => steps (bytes s.file.toNat i.1.1) p.pages i.2 p.relocations
    | .error _ => .finished
  running s i := shown (after s (input s.file i.1.1) (s.mem i.1.2) (i.2 + 1))
  rounds s i := (after s (input s.file i.1.1) (s.mem i.1.2) (i.2 + 1)).rounds -
    (after s (input s.file i.1.1) (s.mem i.1.2) i.2).rounds
  budget s := s.file.toNat + 1

theorem opener_kept : opener.Promise where
  equal s i := by
    have := (open_did (input s.file i.1) (s.mem i.2)).right
    rw [input_view] at this
    exact this
  bounded s i := by
    have := (open_did (input s.file i.1) (s.mem i.2)).rounds
    rw [Sizes.mem, Mem.rounds_holding, Nat.zero_add] at this
    exact this

/-- What stays true from call to call. -/
theorem after_did (s : Sizes) (t : Input s.file) (m : Mem s.words) : ∀ calls,
    Sane s.file.toNat (cursor (after s t m calls)) ∧
      ((after s t m calls).read 1).toNat ≤ 2 ^ 20 ∧
      (after s t m calls).read 1 = (after s t m 0).read 1 ∧
      shown (after s t m (calls + 1)) =
        steps t.view ((after s t m 0).read 1).toNat calls (cursor (after s t m 0)) ∧
      (after s t m (calls + 1)).rounds ≤ (after s t m calls).rounds + s.file.toNat + 1 := by
  have o := open_did t m
  have next_ : ∀ calls, Sane s.file.toNat (cursor (after s t m calls)) →
      ((after s t m calls).read 1).toNat ≤ 2 ^ 20 →
      Walked (after s t m calls) (after s t m (calls + 1)) t.view (Spec.Loader.next t.view
        ((after s t m calls).read 1).toNat (cursor (after s t m calls))) :=
    fun calls h p => walk_did t h p
  -- The answers from any call on are the steps from where it left off.
  have goes : ∀ calls, Sane s.file.toNat (cursor (after s t m calls)) ∧
      ((after s t m calls).read 1).toNat ≤ 2 ^ 20 ∧
      (after s t m calls).read 1 = (after s t m 0).read 1 ∧
      ∀ k, steps t.view ((after s t m 0).read 1).toNat (calls + k) (cursor (after s t m 0)) =
        steps t.view ((after s t m 0).read 1).toNat k (cursor (after s t m calls)) := by
    intro calls
    induction calls with
    | zero => exact ⟨o.sane, o.few, rfl, fun k => by rw [Nat.zero_add]⟩
    | succ calls ih =>
      obtain ⟨sane, few, same, e⟩ := ih
      have d := next_ calls sane few
      refine ⟨d.sane, by rw [d.pages]; exact few, d.pages.trans same, fun k => ?_⟩
      rw [show calls + 1 + k = calls + (k + 1) by omega, e]
      rw [same] at d
      have stays := d.stays
      have shows := d.shows
      rw [same] at stays
      generalize hx : Spec.Loader.next t.view ((after s t m 0).read 1).toNat
        (cursor (after s t m calls)) = x at shows stays
      cases x with
      | word o c =>
        rw [shows.2.2]
        simp only [steps, hx]
      | finished =>
        rw [Spec.Loader.steps_last hx (by simp), Spec.Loader.steps_last (stays (by simp) _)
          (by simp)]
      | malformed =>
        rw [Spec.Loader.steps_last hx (by simp), Spec.Loader.steps_last (stays (by simp) _)
          (by simp)]
  intro calls
  obtain ⟨sane, few, same, e⟩ := goes calls
  have d := next_ calls sane few
  refine ⟨sane, few, same, ?_, d.rounds⟩
  rw [d.shows.eq, same]
  exact (e 0).symm

theorem goer_kept : goer.Promise where
  equal s i := by
    obtain ⟨-, -, -, e, -⟩ := after_did s (input s.file i.1.1) (s.mem i.1.2) i.2
    have o := open_did (input s.file i.1.1) (s.mem i.1.2)
    rw [input_view] at e o
    simp only [goer]
    rw [e]
    rw [← o.right]
    show steps _ ((openProgram _ _).read 1).toNat _ (cursor (openProgram _ _)) = _
    unfold outcome
    by_cases z : (openProgram (input s.file i.1.1) (s.mem i.1.2)).read 0 = 0
    · rw [ite_eq_left z]
    · rw [ite_eq_right z, o.none_ z]
      exact Spec.Loader.steps_last (by rfl) (by simp) _
  bounded s i := by
    obtain ⟨-, -, -, -, r⟩ := after_did s (input s.file i.1.1) (s.mem i.1.2) i.2
    simp only [goer]; omega

end LeanBoot.Core.Loader

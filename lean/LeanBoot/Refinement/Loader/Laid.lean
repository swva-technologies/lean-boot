-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Loader
import LeanBoot.Refinement.Text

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
  generalize file.little (at0 + 40 * i + 16) 4 = given at h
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

theorem walk_word {file : Bytes} {pages : Nat} : ∀ {most c o c'},
    walk file pages most c = .word o c' → o + 8 ≤ 4096 * pages := by
  intro most
  induction most with
  | zero => intro _ _ _ h; cases h
  | succ k ih =>
    intro c o c' h
    unfold walk at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · split at h
        · exact ih h
        · cases h
    · split at h
      · exact ih h
      · split at h
        · next c => cases h; exact c.2
        · cases h

/-- The answer to call `k` for the next word, counted from 0, each call going on where the one
before it ended. After a last answer every answer is the same. -/
def steps (file : Bytes) (pages : Nat) : (k : Nat) → Cursor → Next
  | 0, c => next file pages c
  | k + 1, c => match next file pages c with
    | .word _ c => steps file pages k c
    | last => last

theorem steps_word {file : Bytes} {pages : Nat} : ∀ {k c o c'},
    steps file pages k c = .word o c' → o + 8 ≤ 4096 * pages := by
  intro k
  induction k with
  | zero => intro _ _ _ h; exact walk_word h
  | succ k ih =>
    intro c o c' h
    unfold steps at h
    split at h
    · exact ih h
    · next x => exact absurd h (x o c')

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

theorem opened_ok {room : Nat} {file : Bytes} {p : Program} (h : opened room file = .ok p) :
    Laid file.size p.pages p.parts ∧ p.entry % 4 = 0 ∧ p.parts.any (·.runs p.entry) = true := by
  unfold opened at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · next c =>
      split at h
      · cases h
      · simp only [bind, Except.bind] at h
        split at h
        · cases h
        · next ps e =>
          split at h
          · next d =>
            split at h
            · cases h
            · cases h
              exact ⟨(parts_ok (by omega) (by omega) e).2, d⟩
          · cases h

end LeanBoot.Spec.Loader

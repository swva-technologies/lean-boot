-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.MemoryMap.Change
import LeanBoot.Refinement.MemoryMap.Safe

/-!
# Memory map: each call answers as the specification says

One theorem for each call that a program can make: from words that hold a good state, the
words it leaves hold the specification's new state and show its reply.
-/

namespace LeanBoot.Core.MemoryMap

open LeanBoot.MemoryMap LeanBoot.Spec.MemoryMap
open Mem (word put)
open Rows

variable {w : UInt64} {m : Mem w} {s : State}

/-! ## Kinds and places -/

theorem askable_eq {k : UInt64} {kind : Kind} (h : KindFits kind) (e : k.toNat = number kind) :
    askable k = Spec.MemoryMap.askable kind := by
  have big : ∀ x : Nat, x < 7 ∨ x = 7 ∨ x = 9 ∨ x = 10 → k.toNat = x → k = UInt64.ofNat x := by
    intro x hx e; apply UInt64.toNat_inj.mp; rw [e, UInt64.toNat_ofNat']; omega
  cases kind with
  | custom n =>
    simp only [number] at e
    have h1 : 0x70000000 ≤ n := h.1
    simp only [askable, Spec.MemoryMap.askable]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, e]
    omega
  | _ => rw [big _ (by simp [number]) e]; rfl

theorem grain_eq {k : UInt64} {kind : Kind} (h : Named kind) (e : k.toNat = number kind) :
    (grain k).toNat = Spec.MemoryMap.grain kind := by
  have big : ∀ x : Nat, x < 7 ∨ x = 7 ∨ x = 9 ∨ x = 10 → k.toNat = x → k = UInt64.ofNat x := by
    intro x hx e; apply UInt64.toNat_inj.mp; rw [e, UInt64.toNat_ofNat']; omega
  cases kind with
  | custom n =>
    have h1 : 0x70000000 ≤ n := by
      rcases h with h | h
      · cases h
      · simp only [Spec.MemoryMap.askable, Bool.decide_and, Bool.and_eq_true,
          decide_eq_true_eq] at h
        exact h.1
    simp only [number] at e
    unfold grain
    rw [ite_eq_right]
    · rfl
    · simp only [← UInt64.toNat_inj, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, e]; omega
  | _ => rw [big _ (by simp [number]) e]; rfl

theorem up_eq {n g : UInt64} {n' g' : Nat} (hn : n.toNat = n') (hg : g.toNat = g')
    (h : g' = 1 ∨ g' = 16) (small : n' ≤ 2 ^ 52) :
    (up n g).toNat = Spec.MemoryMap.up n' g' := by
  subst hn
  have : g = 1 ∨ g = 16 := by
    rcases h with rfl | rfl
    · exact .inl (UInt64.toNat_inj.mp hg)
    · exact .inr (UInt64.toNat_inj.mp hg)
  rcases this with rfl | rfl <;> cases hg <;>
    simp only [up, Spec.MemoryMap.up, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div,
      UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceSub,
      Nat.reduceAdd] <;> omega

/-- A mode and an address say where a program wants its pages. -/
def Says (mode address : UInt64) : Place → Prop
  | .any => mode = 0
  | .below limit => mode = 1 ∧ address.toNat = limit
  | .exactly a => mode = 2 ∧ address.toNat = a

theorem spot_eq {mode address first stop n g : UInt64} {place : Place} {r : Run} {n' g' : Nat}
    (hp : Says mode address place) (h1 : first.toNat = r.first) (h2 : stop.toNat = r.stop)
    (low : r.stop ≤ pageLimit) (hn : n.toNat = n') (hg : g.toNat = g')
    (h : g' = 1 ∨ g' = 16) :
    (spot mode address first stop n g).toNat = Spec.MemoryMap.spot place r n' g' := by
  have small : pageLimit = 4503599627370496 := rfl
  rw [small] at low
  subst hn
  have ha := address.toNat_lt
  have hg' : g = 1 ∨ g = 16 := by
    rcases h with rfl | rfl
    · exact .inl (UInt64.toNat_inj.mp hg)
    · exact .inr (UInt64.toNat_inj.mp hg)
  -- Below a limit, or anywhere.
  have under : ∀ top : UInt64, top.toNat ≤ r.stop →
      (if n ≤ top ∧ first ≤ (top - n) / g * g then (top - n) / g * g else 0).toNat =
        Spec.MemoryMap.spot.under r n.toNat g' top.toNat := by
    intro top ht
    unfold spot.under
    dsimp only
    by_cases c : n.toNat ≤ top.toNat
    case neg =>
      rw [ite_eq_right fun x => c (UInt64.le_iff_toNat_le.mp x.1), ite_eq_right fun x => c x.1]; rfl
    have e : ((top - n) / g * g).toNat = (top.toNat - n.toNat) / g' * g' := by
      have := top.toNat_lt
      have es : (top - n).toNat = top.toNat - n.toNat := by rw [UInt64.toNat_sub]; omega
      rw [UInt64.toNat_mul, UInt64.toNat_div, es, hg]
      rcases h with rfl | rfl <;> omega
    simp only [UInt64.le_iff_toNat_le, e, h1]
    split
    · exact e
    · rfl
  unfold spot Spec.MemoryMap.spot
  dsimp only
  cases place with
  | any =>
    cases hp
    dsimp only
    have et : (if (0 : UInt64) = 0 ∨ stop ≤ address / 4096 + (address % 4096 + 1) / 4096 then stop
        else address / 4096 + (address % 4096 + 1) / 4096) = stop := ite_eq_left (.inl rfl)
    rw [ite_eq_right (by decide), et, under _ (by omega), h2]
  | below limit =>
    obtain ⟨rfl, rfl⟩ := hp
    have el : (address / 4096 + (address % 4096 + 1) / 4096).toNat = (address.toNat + 1) / 4096 := by
      simp only [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod]
      omega
    rw [ite_eq_right (by decide)]
    have et : (if (1 : UInt64) = 0 ∨ stop ≤ address / 4096 + (address % 4096 + 1) / 4096 then stop
        else address / 4096 + (address % 4096 + 1) / 4096).toNat =
        min r.stop ((address.toNat + 1) / 4096) := by
      by_cases c : stop ≤ address / 4096 + (address % 4096 + 1) / 4096
      · rw [ite_eq_left (.inr c)]; rw [UInt64.le_iff_toNat_le, el] at c; omega
      · rw [ite_eq_right (by simp [c]), el]; rw [UInt64.le_iff_toNat_le, el] at c; omega
    rw [under _ (by rw [et]; omega), et]
  | exactly a =>
    obtain ⟨rfl, rfl⟩ := hp
    dsimp only
    rw [ite_eq_left rfl]
    have e : (address % 4096 = 0 ∧ address / 4096 % g = 0 ∧ first ≤ address / 4096 ∧
        address / 4096 ≤ stop ∧ n ≤ stop - address / 4096) ↔
        (address.toNat % 4096 = 0 ∧ address.toNat / 4096 % g' = 0 ∧ r.first ≤ address.toNat / 4096 ∧
          address.toNat / 4096 + n.toNat ≤ r.stop) := by
      simp only [← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.toNat_mod, UInt64.toNat_div,
        UInt64.toNat_sub, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h1, h2, hg]
      omega
    by_cases c : address.toNat % 4096 = 0 ∧ address.toNat / 4096 % g' = 0 ∧
        r.first ≤ address.toNat / 4096 ∧ address.toNat / 4096 + n.toNat ≤ r.stop
    · rw [ite_eq_left c, ite_eq_left (e.mpr c)]; simp
    · rw [ite_eq_right c, ite_eq_right fun x => c (e.mp x)]; rfl

theorem owner_eq {r : Run} {tag : UInt64} (h : Named r.kind) (e : tag.toNat = field r 2) :
    (owner tag).toNat = ownerNumber r.owner := by
  have := number_lt h
  simp only [field] at e
  simp only [owner, UInt64.toNat_div, e, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem owner_test {r : Run} {tag : UInt64} (h : Named r.kind) (e : tag.toNat = field r 2)
    (o : Owner) (v : UInt64) (hv : v.toNat = ownerNumber o) :
    (owner tag == v) = decide (r.owner = o) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, owner_eq h e, hv]
  exact ⟨ownerNumber_inj, fun x => by rw [x]⟩

/-! ## What a search leads to -/

/-- After a search, either nothing was found, and then no place is one of the map, or the
run at the place in word 5 was. -/
theorem found_at {good' : Run → Bool} (g : Good (room w) s) (hh : Holds m s) {m0 : Mem w}
    (h : Searched m0 m s.runs (Spec.MemoryMap.last good' s.runs)) :
    (Spec.MemoryMap.last good' s.runs = none ∧ ¬ word m 5 - 1 < slots w) ∨
    ∃ pre post r, Spec.MemoryMap.last good' s.runs = some (pre.length, r) ∧
      s.runs = pre ++ r :: post ∧ good' r = true ∧ Sound r ∧ (word m 5 - 1).toNat = pre.length ∧
      ∃ c : word m 5 - 1 < slots w,
        (part m (word m 5 - 1) 0 c).toNat = r.first ∧ (part m (word m 5 - 1) 1 c).toNat = r.count ∧
        (part m (word m 5 - 1) 2 c).toNat = field r 2 ∧ (part m (word m 5 - 1) 3 c).toNat = r.asked := by
  have f := h.found
  have lt := room_lt w
  cases e : Spec.MemoryMap.last good' s.runs with
  | none =>
    rw [e] at f
    refine .inl ⟨rfl, ?_⟩
    rw [slot_lt m, Mem.word_eq]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, f, UInt64.toNat_sub]
    omega
  | some x =>
    obtain ⟨i, r⟩ := x
    obtain ⟨pre, post, el, rfl, t, -⟩ := last_some e
    rw [e] at f
    have hi : (word m 5 - 1).toNat = pre.length := pred_toNat (by rw [Mem.word_eq]; exact f.1)
    have fits := g.fits
    rw [el, List.length_append, List.length_cons] at fits
    have c : word m 5 - 1 < slots w := by rw [slot_lt m, hi]; omega
    have a : At m (word m 5 - 1).toNat r := by
      have l := hh.lays
      rw [el, Lays.append, Lays.cons, Nat.zero_add] at l
      rw [hi]; exact l.2.1
    exact .inr ⟨pre, post, r, rfl, el, t, g.sound r (by rw [el]; simp), hi, c,
      part_eq c (by decide) a, part_eq c (by decide) a, part_eq c (by decide) a,
      part_eq c (by decide) a⟩

theorem Answers.after {m0 m' : Mem w} {a b : Nat} {x : State × Reply} (h : Answers m m' b x)
    (r : m.rounds ≤ m0.rounds + a) {c : Nat} (hc : a + b ≤ c) : Answers m0 m' c x :=
  ⟨h.holds, h.replies, by have := h.rounds; omega⟩

/-- Clearing the address takes no rounds. -/
theorem Answers.cleared {m' : Mem w} {b : Nat} {x : State × Reply}
    (h : Answers (put m 1 0) m' b x) : Answers m m' b x := ⟨h.holds, h.replies, h.rounds⟩

/-- The most rounds of a call but `take`. -/
def callRounds (w : UInt64) : Nat := 3 * room w

/-! ## Giving out -/

theorem give_shows (g : Good (room w) s) (hh : Holds m s)
    {kind_ owner_ mode address n asked failure : UInt64} {kind : Kind} {whose : Owner} {place : Place}
    {n' asked' : Nat} {failure' : Refusal} (hk : kind_.toNat = number kind) (hn' : Named kind)
    (ho : owner_.toNat = ownerNumber whose) (hp : Says mode address place) (hn : n.toNat = n')
    (ha : asked.toNat = asked') (some_ : 0 < n') (hf : failure = status failure')
    (sound : ∀ first, first ≠ 0 → first % Spec.MemoryMap.grain kind = 0 → first + n' ≤ pageLimit →
      Sound ⟨first, n', kind, whose, asked'⟩) :
    Answers m (give m kind_ owner_ mode address n asked failure) (callRounds w)
      (s.give (room w) kind whose place n' asked' failure') := by
  have hg := grain_eq hn' hk
  have small : pageLimit = 4503599627370496 := rfl
  have fits := g.fits
  have spot_ : ∀ r ∈ s.runs, ∀ first stop : UInt64, first.toNat = r.first → stop.toNat = r.stop →
      (spot mode address first stop n (grain kind_)).toNat =
        Spec.MemoryMap.spot place r n' (Spec.MemoryMap.grain kind) :=
    fun r hr first stop h1 h2 => spot_eq hp h1 h2 (g.sound r hr).low hn hg (grain_cases kind)
  have tests : Tests s.runs
      (fun first count tag _ =>
        owner tag == 0 && spot mode address first (first + count) n (grain kind_) != 0)
      (fun r => r.owner = .free ∧ Spec.MemoryMap.spot place r n' (Spec.MemoryMap.grain kind) ≠ 0) := by
    intro r hr first count tag _ h0 h1 h2 _
    have sr := g.sound r hr
    have low := sr.low
    simp only [Run.stop, small] at low
    have es : (first + count).toNat = r.stop := by
      simp only [Run.stop, UInt64.toNat_add, h0, h1]; omega
    dsimp only
    rw [owner_test sr.named h2 .free 0 rfl, Bool.decide_and]
    congr 1
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, ← UInt64.toNat_inj,
      spot_ r hr first _ h0 es]
    rfl
  have l := last_did hh fits tests
  have hh' := l.holds hh
  have rd := l.rounds
  unfold give State.give
  dsimp only
  generalize last m _ = m' at *
  unfold callRounds
  rcases found_at g hh' l with ⟨e, c⟩ | ⟨pre, post, r, e, el, t, sr, hi, c, x0, x1, x2, x3⟩
  · rw [dite_eq_right c, e]
    exact refuse hh' _ _ hf (by omega)
  · rw [dite_eq_left c, e]
    dsimp only
    simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at t
    have low := sr.low
    simp only [Run.stop, small] at low
    have es : (part m' (word m' 5 - 1) 0 c + part m' (word m' 5 - 1) 1 c).toNat = r.stop := by
      simp only [Run.stop, UInt64.toNat_add, x0, x1]; omega
    have ep := spot_ r (by rw [el]; simp) _ _ x0 es
    obtain ⟨p1, p2, p3, -⟩ := spot_right t.2
    generalize spot mode address _ _ n (grain kind_) = page at *
    generalize Spec.MemoryMap.spot place r n' (Spec.MemoryMap.grain kind) = page' at *
    simp only [Run.stop] at p2
    have ea : (page * 4096).toNat = 4096 * page' := by
      rw [UInt64.toNat_mul, ep]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have nl := number_lt hn'
    have ch := change_shows (first := page) (count := n)
      (tag := owner_ * 4294967296 + kind_) (asked := asked) (address := page * 4096)
      (new := ⟨page', n', kind, whose, asked'⟩) (reply := .block (4096 * page')) g hh' el hi
      ⟨p1, p2, .inl (sr.plain (.inl t.1))⟩ (sound _ t.2 p3 (by omega))
      (fun k => by rw [sr.free.mp t.1] at k; cases k)
      ⟨ep, hn, by
        have := ownerNumber_lt whose
        simp only [field, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
          Nat.reduceMod, ho, hk]
        omega, ha⟩
      (.inr ⟨by rw [ea], by rw [ea]; have := t.2; omega⟩)
    exact ch.after rd (by omega)

/-- Clearing the address changes nothing of the state. -/
theorem clear (hh : Holds m s) : Holds (put m 1 0) s ∧ (put m 1 0).read 1 = 0 ∧
    word (put m 1 0) 4 = (if s.ended then 1 else 0) :=
  ⟨hh.put 1 0 (by decide) (by decide), by simp, by simpa using hh.ended⟩

theorem live_word {m' : Mem w} (e : word m' 4 = if s.ended then 1 else 0) :
    (word m' 4 = 0) ↔ s.ended = false := by
  rw [e]; cases s.ended <;> decide

theorem allocatePages_shows (g : Good (room w) s) (hh : Holds m s) {kind_ mode address count : UInt64}
    {kind : Kind} {place : Place} (hf : KindFits kind) (hk : kind_.toNat = number kind)
    (hp : Says mode address place) : Answers m (allocatePages m kind_ mode address count)
      (callRounds w) (step (room w) s (.allocatePages kind place count.toNat)) := by
  obtain ⟨h1, -, h4⟩ := clear hh
  unfold allocatePages step
  dsimp only
  cases ended : s.ended
  case true =>
    rw [ite_eq_right (by rw [live_word h4, ended]; decide), ite_eq_left rfl]
    exact refuse h1 .ended 4 rfl (by simp)
  rw [ite_eq_left ((live_word h4).mpr ended), ite_eq_right Bool.false_ne_true, askable_eq hf hk]
  have c0 : count ≠ 0 ↔ count.toNat ≠ 0 := by rw [ne_eq, ← UInt64.toNat_inj]; rfl
  simp only [c0]
  have hm : mode ≤ 2 := by
    cases place with
    | any => cases hp; decide
    | below => obtain ⟨rfl, -⟩ := hp; decide
    | exactly => obtain ⟨rfl, -⟩ := hp; decide
  simp only [hm, and_true]
  by_cases c : Spec.MemoryMap.askable kind = true ∧ count.toNat ≠ 0
  case neg => rw [ite_eq_right c, ite_eq_right c]; exact refuse h1 .invalidParameter 1 rfl (by simp)
  rw [ite_eq_left c, ite_eq_left c]
  have fail : (if mode = 2 then (3 : UInt64) else 2) = status (missing place) := by
    cases place with
    | any => cases hp; rfl
    | below => obtain ⟨rfl, -⟩ := hp; rfl
    | exactly => obtain ⟨rfl, -⟩ := hp; rfl
  rw [fail]
  have hn : Named kind := .inr c.1
  have gr := grain_eq hn hk
  by_cases b : count.toNat ≤ 2 ^ 52
  · rw [ite_eq_left (by rw [UInt64.le_iff_toNat_le]; exact b)]
    refine Answers.cleared (give_shows (whose := .pages) (owner_ := 2) g h1 hk hn rfl hp (up_eq rfl gr (grain_cases kind) b) ?_
      (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero c.2) (up_right (grain_cases kind)).1) rfl
      (pages_sound c.1 c.2))
    by_cases o : Spec.MemoryMap.grain kind = 1
    · rw [ite_eq_left o, ite_eq_left (UInt64.toNat_inj.mp (by rw [gr, o]; rfl))]; rfl
    · rw [ite_eq_right o, ite_eq_right fun x => o (by rw [← gr, x]; rfl)]
  · -- No run is that long.
    rw [ite_eq_right (by rw [UInt64.le_iff_toNat_le]; exact b)]
    have : Spec.MemoryMap.last (fun r => decide (r.owner = .free ∧ Spec.MemoryMap.spot place r
        (Spec.MemoryMap.up count.toNat (Spec.MemoryMap.grain kind)) (Spec.MemoryMap.grain kind) ≠ 0))
        s.runs = none := by
      cases e : Spec.MemoryMap.last _ s.runs with
      | none => rfl
      | some x =>
        obtain ⟨hr, t⟩ := found_in (i := x.1) (r := x.2) e
        simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at t
        have := (spot_right t.2).2.1
        have := (up_right (n := count.toNat) (grain_cases kind)).1
        have := (g.sound _ hr).low
        simp only [pageLimit] at this; omega
    unfold State.give
    dsimp only
    rw [this]
    exact refuse h1 _ _ rfl (by simp)

theorem allocatePool_shows (g : Good (room w) s) (hh : Holds m s) {kind_ bytes : UInt64}
    {kind : Kind} (hf : KindFits kind) (hk : kind_.toNat = number kind) :
    Answers m (allocatePool m kind_ bytes) (callRounds w)
      (step (room w) s (.allocatePool kind bytes.toNat)) := by
  obtain ⟨h1, -, h4⟩ := clear hh
  unfold allocatePool step
  dsimp only
  cases ended : s.ended
  case true =>
    rw [ite_eq_right (by rw [live_word h4, ended]; decide), ite_eq_left rfl]
    exact refuse h1 .ended 4 rfl (by simp)
  rw [ite_eq_left ((live_word h4).mpr ended), ite_eq_right Bool.false_ne_true, askable_eq hf hk]
  by_cases c : Spec.MemoryMap.askable kind = true
  case neg => rw [ite_eq_right c, ite_eq_right c]; exact refuse h1 .invalidParameter 1 rfl (by simp)
  rw [ite_eq_left c, ite_eq_left c]
  have hn : Named kind := .inr c
  have gr := grain_eq hn hk
  have es : (if bytes = 0 then (1 : UInt64) else bytes).toNat = max bytes.toNat 1 := by
    split
    next e => subst e; rfl
    next e =>
      have : bytes.toNat ≠ 0 := fun x => e (UInt64.toNat_inj.mp x)
      omega
  generalize (if bytes = 0 then (1 : UInt64) else bytes) = size at *
  have lt := size.toNat_lt
  refine Answers.cleared (give_shows (whose := .block) (owner_ := 3) (place := .any) g h1 hk hn rfl rfl
    (up_eq ?_ gr (grain_cases kind) ?_) es
    (Nat.lt_of_lt_of_le (Nat.succ_pos _) (up_right (grain_cases kind)).1) rfl
    (block_sound c (by omega)))
  · rw [← es]
    simp only [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_sub, UInt64.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
    omega
  · omega

/-! ## Taking back -/

/-- Changing a run to free memory. -/
theorem free_shows (g : Good (room w) s) (hh : Holds m s) {pre post : List Run} {r : Run}
    (e : s.runs = pre ++ r :: post) {i first count : UInt64} (hi : i.toNat = pre.length)
    {first' count' : Nat} (h1 : first.toNat = first') (h2 : count.toNat = count') (h0 : 0 < count')
    (hw : Within r ⟨first', count', .free, .free, 0⟩)
    (hr : r.kind.isRuntime = true → first' = r.first ∧ first' + count' = r.stop) :
    Answers m (change m i first count 7 0 0) (2 * room w)
      (s.free (room w) pre.length r first' count') :=
  change_shows g hh e hi hw
    (free_sound h0 (Nat.le_trans hw.stop (g.sound r (by rw [e]; simp)).low)) hr
    ⟨h1, h2, rfl, rfl⟩ (.inl ⟨rfl, rfl⟩)

theorem freePages_shows (g : Good (room w) s) (hh : Holds m s) (address count : UInt64) :
    Answers m (freePages m address count) (callRounds w)
      (step (room w) s (.freePages address.toNat count.toNat)) := by
  obtain ⟨h1, -, h4⟩ := clear hh
  have small : pageLimit = 4503599627370496 := rfl
  have fits := g.fits
  unfold freePages step
  dsimp only
  cases ended : s.ended
  case true =>
    rw [ite_eq_right (by rw [live_word h4, ended]; decide), ite_eq_left rfl]
    exact refuse h1 .ended 4 rfl (by simp)
  rw [ite_eq_left ((live_word h4).mpr ended), ite_eq_right Bool.false_ne_true]
  have ec : (address % 4096 = 0 ∧ count ≠ 0) ↔ (address.toNat % 4096 = 0 ∧ count.toNat ≠ 0) := by
    simp only [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
  by_cases c : address.toNat % 4096 = 0 ∧ count.toNat ≠ 0
  case neg =>
    rw [ite_eq_right c, ite_eq_right fun x => c (ec.mp x)]
    exact refuse h1 .invalidParameter 1 rfl (by simp)
  rw [ite_eq_left c, ite_eq_left (ec.mpr c)]
  have ep : (address / 4096).toNat = address.toNat / 4096 := by simp [UInt64.toNat_div]
  generalize address / 4096 = page at *
  have tests : Tests s.runs
      (fun first count tag _ => owner tag == 2 && first ≤ page && page < first + count)
      (fun r => r.owner = .pages ∧ r.first ≤ address.toNat / 4096 ∧ address.toNat / 4096 < r.stop) := by
    intro r hr first count tag _ h0 h1 h2 _
    have sr := g.sound r hr
    have low := sr.low
    simp only [Run.stop, small] at low
    dsimp only
    rw [owner_test sr.named h2 .pages 2 rfl]
    rw [Bool.and_assoc, Bool.decide_and, Bool.decide_and]
    simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, h0, h1, ep]
    rw [Nat.mod_eq_of_lt (by omega)]
    rfl
  have l := last_did h1 fits tests
  have hh' := l.holds h1
  have rd := l.rounds
  rw [Mem.rounds_put] at rd
  generalize last _ _ = m' at *
  unfold callRounds
  rcases found_at g hh' l with ⟨e, c'⟩ | ⟨pre, post, r, e, el, t, sr, hi, c', x0, x1, x2, x3⟩
  · rw [dite_eq_right c', e]
    exact refuse hh' .notFound 3 rfl (by omega)
  rw [dite_eq_left c', e]
  dsimp only
  simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at t
  have low := sr.low
  simp only [Run.stop, small] at low t
  generalize part m' (word m' 5 - 1) 0 c' = f at *
  generalize part m' (word m' 5 - 1) 1 c' = n at *
  generalize part m' (word m' 5 - 1) 3 c' = a at *
  have ea : a = 0 ↔ r.asked = 0 := by rw [← UInt64.toNat_inj, x3]; rfl
  by_cases a0 : r.asked = 0
  · rw [ite_eq_left (ea.mpr a0), ite_eq_left a0]
    have en : count ≤ f + n - page ↔ address.toNat / 4096 + count.toNat ≤ r.stop := by
      simp only [UInt64.le_iff_toNat_le, UInt64.toNat_sub, UInt64.toNat_add, x0, x1, ep, Run.stop]
      omega
    by_cases y : address.toNat / 4096 + count.toNat ≤ r.stop
    · rw [ite_eq_left (en.mpr y), ite_eq_left y]
      refine (free_shows g hh' el hi ep rfl (by omega) ⟨t.2.1, y, .inl a0⟩ fun k => ?_).after rd
        (by omega)
      have := (sr.large t.1 (by rw [runtime_grain k]; decide)).1; omega
    · rw [ite_eq_right fun x => y (en.mp x), ite_eq_right y]
      exact refuse hh' .notFound 3 rfl (by omega)
  · rw [ite_eq_right fun x => a0 (ea.mp x), ite_eq_right a0]
    have ew : (page = f ∧ count = a) ↔ (address.toNat / 4096 = r.first ∧ count.toNat = r.asked) := by
      rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, x0, x3, ep]
    by_cases y : address.toNat / 4096 = r.first ∧ count.toNat = r.asked
    · rw [ite_eq_left (ew.mpr y), ite_eq_left y]
      exact (free_shows g hh' el hi x0 x1 sr.full
        ⟨Nat.le_refl _, Nat.le_refl _, .inr ⟨rfl, rfl⟩⟩ fun _ => ⟨rfl, rfl⟩).after rd (by omega)
    · rw [ite_eq_right fun x => y (ew.mp x), ite_eq_right y]
      exact refuse hh' .invalidParameter 1 rfl (by omega)

theorem freePool_shows (g : Good (room w) s) (hh : Holds m s) (address : UInt64) :
    Answers m (freePool m address) (callRounds w) (step (room w) s (.freePool address.toNat)) := by
  obtain ⟨h1, -, h4⟩ := clear hh
  have small : pageLimit = 4503599627370496 := rfl
  have fits := g.fits
  unfold freePool step
  dsimp only
  cases ended : s.ended
  case true =>
    rw [ite_eq_right (by rw [live_word h4, ended]; decide), ite_eq_left rfl]
    exact refuse h1 .ended 4 rfl (by simp)
  rw [ite_eq_left ((live_word h4).mpr ended), ite_eq_right Bool.false_ne_true]
  have tests : Tests s.runs
      (fun first _ tag _ => owner tag == 3 && first * 4096 == address)
      (fun r => r.owner = .block ∧ 4096 * r.first = address.toNat) := by
    intro r hr first count tag _ h0 h1 h2 _
    have sr := g.sound r hr
    have low := sr.low
    have full := sr.full
    simp only [Run.stop, small] at low
    dsimp only
    rw [owner_test sr.named h2 .block 3 rfl, Bool.decide_and]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_mul, h0]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have l := last_did h1 fits tests
  have hh' := l.holds h1
  have rd := l.rounds
  rw [Mem.rounds_put] at rd
  generalize last _ _ = m' at *
  unfold callRounds
  rcases found_at g hh' l with ⟨e, c'⟩ | ⟨pre, post, r, e, el, t, sr, hi, c', x0, x1, x2, x3⟩
  · rw [dite_eq_right c', e]
    exact refuse hh' .invalidParameter 1 rfl (by omega)
  rw [dite_eq_left c', e]
  exact (free_shows g hh' el hi x0 x1 sr.full
    ⟨Nat.le_refl _, Nat.le_refl _, .inr ⟨rfl, rfl⟩⟩ fun _ => ⟨rfl, rfl⟩).after rd (by omega)

/-! ## The end of boot services -/

theorem exit_shows (hh : Holds m s) (key : UInt64) :
    Answers m (exit m key) (callRounds w) (step (room w) s (.exit key.toNat)) := by
  obtain ⟨h1, h0, h4⟩ := clear hh
  unfold exit step
  dsimp only
  cases ended : s.ended
  case true =>
    rw [ite_eq_right (by rw [live_word h4, ended]; decide), ite_eq_left rfl]
    exact refuse h1 .ended 4 rfl (by simp)
  rw [ite_eq_left ((live_word h4).mpr ended), ite_eq_right Bool.false_ne_true]
  have e : key = word (put m 1 0) 3 ↔ key.toNat = s.key := by
    rw [← UInt64.toNat_inj, Mem.word_eq]
    exact Iff.of_eq (congrArg (key.toNat = ·) h1.key)
  by_cases c : key.toNat = s.key
  · rw [ite_eq_left (e.mpr c), ite_eq_left c]
    exact ⟨⟨by simpa using h1.count, by simpa using h1.key, by simp,
      (h1.lays.put _ _ _).put _ _ _⟩, by simp [Replies], by simp⟩
  · rw [ite_eq_right fun x => c (e.mp x), ite_eq_right c]
    exact refuse h1 .invalidParameter 1 rfl (by simp)

end LeanBoot.Core.MemoryMap

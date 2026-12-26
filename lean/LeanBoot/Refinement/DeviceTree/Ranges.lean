-- SPDX-License-Identifier: MIT
import LeanBoot.Refinement.DeviceTree.Values

/-!
# Device tree reader: ranges

The two loops that add a finding for each range: over a node's `reg`, and over the
reservation block.
-/

-- A chain of stores is simplified by one list of rules, not all of use in each place.
set_option linter.unusedSimpArgs false

namespace LeanBoot.Core.DeviceTree

open LeanBoot.Spec.DeviceTree
open Mem (word put)

variable {n w : UInt64} {t : Input n} {h : Header} {m : Mem w} {node : Node}

/-- How many findings fit in `w` words. -/
abbrev roomIn (w : UInt64) : Nat := (w.toNat - 32) / 8

theorem double_eq (p : UInt64) (hp : p.toNat + 8 ≤ n.toNat) :
    (double t p).toNat = t.view.big p.toNat 8 := by
  have hn := n.toNat_lt
  have e : (p + 4).toNat = p.toNat + 4 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have h1 := cell_eq t p (by omega)
  have h2 := cell_eq t (p + 4) (by omega)
  have b1 := big4_lt t.view p.toNat
  have b2 := big4_lt t.view (p.toNat + 4)
  rw [e] at h2
  rw [double, big8]
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    h1, h2]
  omega

/-- A number of one cell or two. -/
theorem wide_eq (p : UInt64) (a : Nat) (ha : a = 1 ∨ a = 2) (hp : p.toNat + 4 * a ≤ n.toNat) :
    (if a = 1 then t.cell p else double t p).toNat = t.view.big p.toNat (4 * a) := by
  rcases ha with rfl | rfl
  · exact cell_eq t p hp
  · exact double_eq p hp

theorem next_eq (k : UInt64) (kind : Kind) (hk : k.toNat = code kind) :
    (next k).toNat = codeOf kind.next? := by
  obtain rfl : k = UInt64.ofNat (code kind) := by
    apply UInt64.toNat_inj.mp; rw [hk]; cases kind <;> rfl
  cases kind <;> rfl

theorem Making.keeps {m m' : Mem w} {f : Finding} (hf : Making m f) (hk : Keeps [0, 1] m m') :
    Making m' f := by
  constructor
  · rw [hk 9 (by decide) (by decide)]; exact hf.kind
  · rw [hk 4 (by decide) (by decide)]; exact hf.start
  · rw [hk 5 (by decide) (by decide)]; exact hf.length
  · rw [hk 10 (by decide) (by decide)]; exact hf.interrupt
  · rw [hk 11 (by decide) (by decide)]; exact hf.flag
  · rw [hk 12 (by decide) (by decide)]; exact hf.link

/-- The status is 0 exactly for an answer that is no refusal. -/
theorem Shows.zero {m : Mem w} {a : Answer} (h : Shows m a) (h0 : m.read 0 = 0) :
    ∃ found, a = .ok found ∧ Holds m found := by
  match a with
  | .ok found => exact ⟨found, rfl, h.2⟩
  | .error .malformed => exact absurd (h0.symm.trans h) (by decide)
  | .error .full => exact absurd (h0.symm.trans h) (by decide)

theorem Shows.nonzero {m : Mem w} {a : Answer} (h : Shows m a) (h0 : m.read 0 ≠ 0) :
    ∃ e, a = .error e := by
  match a with
  | .ok found => exact absurd h.1 h0
  | .error e => exact ⟨e, rfl⟩

/-- One loop does the ranges of `reg` and those of `dma-ranges`, which have `lead` cells more
before each address. -/
theorem ranged_did {x : UInt64} {v : Span} (hv' : Packs n x (some v)) {found : List Finding}
    {f : Finding} (hh : Holds m found) (hf : Making m f) (h0 : m.read 0 = 1) {l c : UInt64}
    {lead a z : Nat} (hlead : l.toNat = lead ∧ lead ≤ 2) (hc : Cells c (some (a, z)))
    {most : Nat} (hm : v.length ≤ most) :
    Did [0, 1, 9] m (ranged t m x l c)
      (match rangesOf? t.view v lead a z with
        | none => .error .malformed
        | some ranges => placeAll (roomIn w) f ranges found) (most + 1) := by
  unfold ranged rangesOf?
  have hl := hv'.length
  have hs := hv'.start
  have h1 := hv'.2.2.1
  have h2 := hv'.2.2.2
  obtain ⟨hl0, hl2⟩ := hlead
  obtain ⟨hc, ha, hz⟩ := hc
  have ea : (c / 4).toNat = a := by
    simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have ez : (c % 4).toNat = z := by
    simp only [UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have es : ((l + c / 4 + c % 4) * 4).toNat = 4 * (lead + a + z) := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, ea, ez, hl0, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    omega
  have ia : (c / 4 = 1) = (a = 1) := by rw [← UInt64.toNat_inj, ea]; rfl
  have iz : (c % 4 = 1) = (z = 1) := by rw [← UInt64.toNat_inj, ez]; rfl
  have ea4 : (c / 4 * 4).toNat = 4 * a := by
    simp only [UInt64.toNat_mul, ea, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have el4 : (l * 4).toNat = 4 * lead := by
    simp only [UInt64.toNat_mul, hl0, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have il0 : (l = 0) = (lead = 0) := by rw [← UInt64.toNat_inj, hl0]; rfl
  have il1 : (l = 1) = (lead = 1) := by rw [← UInt64.toNat_inj, hl0]; rfl
  simp only [ia, iz, il0, il1]
  generalize (l + c / 4 + c % 4) * 4 = size at es
  generalize hS : 4 * (lead + a + z) = S at es
  have S8 : 8 ≤ S := by omega
  have eq : (length x / size).toNat = v.length / S := by rw [UInt64.toNat_div, hl, es]
  have hq : v.length / S * S ≤ v.length := Nat.div_mul_le_self _ _
  have em : (length x / size * size).toNat = v.length / S * S := by
    rw [UInt64.toNat_mul, eq, es]; omega
  have whole : (length x / size * size = length x) ↔ v.length % S = 0 := by
    rw [← UInt64.toNat_inj, em, hl]
    have := Nat.div_add_mod v.length S
    rw [Nat.mul_comm] at this
    omega
  generalize length x / size = count at *
  simp only [whole]
  by_cases hw : v.length % S = 0
  rotate_left
  · simp only [hw, ite_false]
    exact ⟨h0, Keeps.refl _ m, by omega⟩
  simp only [hw, ite_true]
  have hlen : v.length = v.length / S * S := by
    have := Nat.div_add_mod v.length S
    rw [Nat.mul_comm] at this
    omega
  generalize v.length / S = q at *
  have hqm : q ≤ v.length := by rw [hlen]; exact Nat.le_mul_of_pos_right _ (by omega)
  let g : Nat → Span := fun i =>
    ⟨t.view.big (v.start + i * S + 4 * lead) (4 * a),
      if lead = 0 ∨ t.view.big (v.start + i * S) (4 * lead) =
          t.view.big (v.start + i * S + 4 * lead) (4 * a) then
        t.view.big (v.start + i * S + 4 * lead + 4 * a) (4 * z) else 0⟩
  show Did _ _ _ (placeAll (roomIn w) f ((List.range q).map g) found) _
  refine loop_rule
    (P := fun left p m' => ∃ i f' found', i + left = q + 1 ∧ i ≤ q ∧
      p.toNat = v.start + i * S ∧ Making m' f' ∧ Holds m' found' ∧ m'.read 0 = 1 ∧
      Keeps [0, 1, 9] m m' ∧ m'.rounds ≤ m.rounds + i ∧
      placeAll (roomIn w) f ((List.range q).map g) found =
        placeAll (roomIn w) f' (((List.range q).map g).drop i) found')
    (Q := fun m' => Did [0, 1, 9] m m'
      (placeAll (roomIn w) f ((List.range q).map g) found) (most + 1)) ?_ ?_ ?_
  · rintro left p m' ⟨i, f', found', e, hi, hp, hf', hh', h0', hk, hr, ans⟩
    have at_end : (p = start x + length x) ↔ i = q := by
      rw [← UInt64.toNat_inj, UInt64.toNat_add, hs, hl, hp, hlen]
      have hiq : i * S ≤ q * S := Nat.mul_le_mul_right _ hi
      constructor
      · intro e
        have : i * S = q * S := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      · rintro rfl; omega
    simp only [at_end]
    by_cases last : i = q
    · simp only [last, ite_true]
      rw [ans, last, List.drop_eq_nil_of_le (by simp)]
      exact ⟨⟨by simp, hh'.tick.put _ _ _ (by simp)⟩, Keeps.put (b := m'.tick) hk _ _ _ (by simp),
        by simp; omega⟩
    simp only [last, ite_false]
    have hiq : (i + 1) * S ≤ q * S := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hiq
    have eq : (p + l * 4).toNat = v.start + i * S + 4 * lead := by
      rw [UInt64.toNat_add, el4, hp]; omega
    have ep : (p + l * 4 + c / 4 * 4).toNat = v.start + i * S + 4 * lead + 4 * a := by
      rw [UInt64.toNat_add, ea4, eq]; omega
    have first := wide_eq (t := t) (p + l * 4) a ha (by omega)
    have second := wide_eq (t := t) (p + l * 4 + c / 4 * 4) z hz (by omega)
    have before : lead ≠ 0 → (if lead = 1 then t.cell p else double t p).toNat =
        t.view.big (v.start + i * S) (4 * lead) := fun ne => by
      rw [← hp]; exact wide_eq p lead (by omega) (by omega)
    rw [eq] at first
    rw [ep] at second
    generalize (if a = 1 then t.cell (p + l * 4) else double t (p + l * 4)) = A at first
    generalize (if z = 1 then t.cell (p + l * 4 + c / 4 * 4)
      else double t (p + l * 4 + c / 4 * 4)) = Z' at second
    generalize (if lead = 1 then t.cell p else double t p) = B at before
    have third : (if lead = 0 then Z' else if B = A then Z' else 0).toNat = (g i).length := by
      simp only [g, ← first, ← second]
      by_cases l0 : lead = 0
      · simp [l0]
      · simp only [l0, ite_false, false_or, ← before l0, UInt64.toNat_inj]
        split <;> rfl
    have first : A.toNat = (g i).start := first
    generalize (if lead = 0 then Z' else if B = A then Z' else 0) = Z at third
    have d := place_did (m := m'.tick) hh'.tick ⟨hf'.1, hf'.2, hf'.3, hf'.4, hf'.5, hf'.6⟩
      h0' A Z
    have hr' : (place m'.tick A Z).rounds ≤ m.rounds + (i + 1) := by
      have := d.rounds
      simp only [Mem.rounds_tick] at this; omega
    have k1 : Keeps [0, 1, 9] m (place m'.tick A Z) :=
      Keeps.trans (b := m'.tick) hk (d.keeps.mono (by simp))
    have mk : Making (place m'.tick A Z) f' :=
      Making.keeps (m := m'.tick) ⟨hf'.1, hf'.2, hf'.3, hf'.4, hf'.5, hf'.6⟩ d.keeps
    have here : ((List.range q).map g).drop i = ⟨A.toNat, Z.toNat⟩ ::
        ((List.range q).map g).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      rw [first, third]; simp
    rw [here, placeAll] at ans
    have sh := d.shows_
    generalize Spec.DeviceTree.place (roomIn w) found' { f' with range := ⟨A.toNat, Z.toNat⟩ } = r
      at sh ans
    generalize place m'.tick A Z = m2 at *
    simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    by_cases z0 : m2.read 0 = 0
    · obtain ⟨found2, rfl, hh2⟩ := sh.zero z0
      have hn := next_eq _ _ mk.kind
      simp only [z0, ite_true]
      cases ek : f'.kind.next? with
      | none =>
        have : next (m2.read 9) = 0 := UInt64.toNat_inj.mp (by rw [hn, ek]; rfl)
        simp only [this, ite_true]
        rw [ans]; simp only [ek]
        exact ⟨⟨z0, hh2⟩, k1, by omega⟩
      | some k =>
        have hn : (next (m2.read 9)).toNat = code k := by rw [hn, ek]; rfl
        have : next (m2.read 9) ≠ 0 := by
          intro e0; rw [e0] at hn; have := code_pos k; simp at hn; omega
        simp only [this, ite_false]
        simp only [ek] at ans
        refine ⟨i + 1, { f' with kind := k }, found2, by omega, by omega, ?_, ?_, ?_, by simp, ?_,
          ?_, ans⟩
        · rw [UInt64.toNat_add, hp, es, Nat.add_mul, Nat.one_mul]; omega
        · constructor <;> simp [hn, mk.start, mk.length, mk.interrupt, mk.flag, mk.link]
        · exact (hh2.put _ _ _ (by simp)).put _ _ _ (by simp)
        · exact (k1.put _ _ _ (by simp)).put _ _ _ (by simp)
        · simpa using hr'
    · obtain ⟨e2, rfl⟩ := sh.nonzero z0
      simp only [z0, ite_false]
      rw [ans]
      exact ⟨sh, k1, by omega⟩
  · rintro x m' ⟨i, f', found', e, hi, _⟩; omega
  · refine ⟨0, f, found, ?_, Nat.zero_le _, by rw [hs]; omega, hf, hh, h0, Keeps.refl _ m,
      Nat.le_refl _, rfl⟩
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, eq]
    omega

theorem placed_did (s : Slots t h m node) {found : List Finding} {f : Finding}
    (hh : Holds m found) (hf : Making m f) (h0 : m.read 0 = 1) {c : UInt64}
    {cells : Option (Nat × Nat)} (hc : Cells c cells) {most : Nat}
    (hm : ∀ v, node.value? t.view h "reg" = some v → v.length ≤ most) :
    Did [0, 1, 9] m (placed t m c) (node.placed t.view h cells (roomIn w) f found) (most + 1) := by
  have hv := s.get 4 (by decide) (by decide)
  unfold placed Node.placed Node.ranges?
  generalize value m 4 _ = x at hv
  have hv' : Packs n x (node.value? t.view h "reg") := hv
  generalize node.value? t.view h "reg" = v at hv' hm
  match v, cells with
  | none, _ =>
    obtain rfl : x = 0 := hv'
    simp only [ite_true]
    exact ⟨⟨by simp, hh.put _ _ _ (by simp)⟩, (Keeps.refl _ m).put _ _ _ (by simp), by simp⟩
  | some v, none =>
    obtain rfl : c = 0 := hc
    simp only [hv'.ne_zero, ite_false, ite_true]
    exact ⟨h0, Keeps.refl _ m, by omega⟩
  | some v, some (a, z) =>
    have c0 : c ≠ 0 := by rintro rfl; have := hc.1; simp at this; have := hc.2.1; omega
    simp only [hv'.ne_zero, c0, ite_false]
    exact ranged_did hv' hh hf h0 ⟨rfl, by decide⟩ hc (hm v rfl)

theorem reservations_did {found : List Finding} (hh : Holds m found) (h0 : m.read 0 = 1)
    (hf : Making m { kind := .reserved }) (total p : UInt64) (ht : total.toNat ≤ n.toNat)
    (hs : total.toNat ≤ 2097152) (hp : p.toNat < 4294967296) :
    Did [0, 1] m (DeviceTree.reservations t total p m)
      (Spec.DeviceTree.reservations t.view total.toNat (roomIn w) n.toNat p.toNat found)
      (total.toNat / 16 + 1) := by
  unfold DeviceTree.reservations
  generalize hans : Spec.DeviceTree.reservations _ _ _ _ _ _ = ans
  refine loop_rule
    (P := fun left p' m' => ∃ found', ∃ i, p'.toNat = p.toNat + 16 * i ∧
      (i = 0 ∨ p'.toNat ≤ total.toNat) ∧ Holds m' found' ∧ m'.read 0 = 1 ∧
      Keeps [0, 1] m m' ∧ m'.rounds ≤ m.rounds + i ∧
      Spec.DeviceTree.reservations t.view total.toNat (roomIn w) left p'.toNat found' = ans)
    (Q := fun m' => Did [0, 1] m m' ans (total.toNat / 16 + 1)) ?_ ?_ ?_
  · rintro left p' m' ⟨found', i, hi, hb, hh', h0', hk, hr, e⟩
    have hf' : Making m' { kind := .reserved } := hf.keeps hk
    have e16 : (p' + 16).toNat = p'.toNat + 16 := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have e8 : (p' + 8).toNat = p'.toNat + 8 := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have lt : (total < p' + 16) ↔ total.toNat < p'.toNat + 16 := by
      rw [UInt64.lt_iff_toNat_lt, e16]
    rw [Spec.DeviceTree.reservations] at e
    simp only [lt]
    by_cases c : total.toNat < p'.toNat + 16
    · rw [ite_eq_left c] at e
      simp only [ite_eq_left c]
      subst e
      exact ⟨h0', hk, by simp only [Mem.rounds_tick]; omega⟩
    rw [ite_eq_right c] at e
    simp only [ite_eq_right c]
    have a1 := double_eq (t := t) p' (by omega)
    have a2 := double_eq (t := t) (p' + 8) (by omega)
    rw [e8] at a2
    generalize double t p' = A at a1
    generalize double t (p' + 8) = Z at a2
    rw [← a1, ← a2] at e
    have z : (A = 0 ∧ Z = 0) ↔ (A.toNat = 0 ∧ Z.toNat = 0) := by
      simp [← UInt64.toNat_inj]
    simp only [z]
    by_cases c2 : A.toNat = 0 ∧ Z.toNat = 0
    · rw [ite_eq_left c2] at e
      simp only [ite_eq_left c2]
      subst e
      exact ⟨⟨by simp, hh'.tick.put _ _ _ (by simp)⟩, Keeps.put (b := m'.tick) hk _ _ _ (by simp),
        by simp; omega⟩
    rw [ite_eq_right c2] at e
    simp only [ite_eq_right c2]
    have ft : Making m'.tick { kind := .reserved } := hf'.keeps (Keeps.refl _ m')
    have d : Did [0, 1] m'.tick (place m'.tick A Z)
        (Spec.DeviceTree.place (roomIn w) found'
          { kind := .reserved, range := ⟨A.toNat, Z.toNat⟩ }) 0 :=
      place_did hh'.tick ft h0' A Z
    have hr' : (place m'.tick A Z).rounds ≤ m.rounds + (i + 1) := by
      have := d.rounds
      simp only [Mem.rounds_tick] at this; omega
    have k1 : Keeps [0, 1] m (place m'.tick A Z) := Keeps.trans (b := m'.tick) hk d.keeps
    have sh := d.shows_
    generalize hp2 : Spec.DeviceTree.place _ found' _ = r at sh
    generalize place m'.tick A Z = m2 at *
    simp only [Mem.word_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    by_cases z0 : m2.read 0 = 0
    · obtain ⟨found2, rfl, hh2⟩ := sh.zero z0
      rw [hp2] at e
      simp only [z0, ite_true]
      exact ⟨found2, i + 1, by omega, Or.inr (by omega), hh2.put _ _ _ (by simp), by simp,
        k1.put _ _ _ (by simp), by rw [Mem.rounds_put]; exact hr', by rw [e16]; exact e⟩
    · obtain ⟨e2, rfl⟩ := sh.nonzero z0
      rw [hp2] at e
      simp only [z0, ite_false]
      subst e
      exact ⟨sh, k1, by omega⟩
  · rintro x m' ⟨found', i, hi, hb, hh', h0', hk, hr, e⟩
    subst e
    exact ⟨h0', hk, by omega⟩
  · exact ⟨found, 0, by omega, Or.inl rfl, hh, h0, Keeps.refl _ m, Nat.le_refl _, hans⟩

end LeanBoot.Core.DeviceTree

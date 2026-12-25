-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Virtqueue

/-!
# The virtio queue: the specification keeps the promises

Nothing here is about the running code.
-/

namespace LeanBoot.Spec.Virtqueue

open LeanBoot.Virtqueue

variable {s : State}

/-- The requests made and not completed. -/
def State.pending (s : State) : List Request := s.slots.filterMap id

/-- The answer to a new request in the words of the promises. -/
def Answer.request (buffers : List Span) (writable : Nat) : Answer → Option Request
  | .sent _ ticket .. => some ⟨ticket, buffers, writable⟩
  | _ => none

/-- The answer to a look in the words of the promises. -/
def Answer.completion : Answer → Option (Nat × Nat)
  | .done _ ticket length => some (ticket, length)
  | _ => none

/-- What every state that calls lead to has, for the pool it was started with. -/
structure Good (pool : Span) (s : State) : Prop where
  /-- The numbers of requests differ. -/
  once : (s.pending.map (·.ticket)).Nodup
  /-- Each was given, and none is 0. -/
  given : ∀ r ∈ s.pending, r.ticket ≠ 0 ∧ r.ticket < s.next
  /-- The number of the next request is a 64-bit number and not 0. -/
  some : s.next ≠ 0 ∧ s.next < 2 ^ 64
  /-- Each request was allowed. -/
  allowed : ∀ r ∈ s.pending, allowed s.pool r.buffers r.writable = true
  /-- The state's pool is that pool, or the queue has no descriptors and no pool. -/
  pool : s.pool = pool ∨ s.pool = ⟨0, 0⟩
  /-- The rings' counters have 16 bits. -/
  counts : s.seen < 2 ^ 16 ∧ s.made < 2 ^ 16

/-- A list with one place filled is the old one with one more element, in some order. -/
theorem fill_perm {α : Type} {r : α} : ∀ {l : List (Option α)} {i : Nat} (h : i < l.length),
    l[i] = none → ((l.set i (some r)).filterMap id).Perm (r :: l.filterMap id)
  | a :: l, 0, _, e => by
    simp only [List.getElem_cons_zero] at e; subst e; simp
  | a :: l, i + 1, h, e => by
    have := fill_perm (r := r) (l := l) (i := i) (by simpa using h) (by simpa using e)
    cases a with
    | none => simpa using this
    | some a => simpa using (this.cons a).trans (.swap _ _ _)

/-- Emptying a place takes one element out of the list. -/
theorem empty_erase {α : Type} [DecidableEq α] {r : α} : ∀ {l : List (Option α)} {i : Nat}
    (h : i < l.length), l[i] = some r → (l.filterMap id).Nodup →
      (l.set i none).filterMap id = (l.filterMap id).erase r
  | a :: l, 0, _, e, _ => by
    simp only [List.getElem_cons_zero] at e; subst e; simp
  | a :: l, i + 1, h, e, n => by
    have e' : l[i]'(by simpa using h) = some r := by simpa using e
    cases a with
    | none =>
      simpa using empty_erase (l := l) (i := i) (by simpa using h) e' (by simpa using n)
    | some a =>
      have n' : a ∉ l.filterMap id ∧ (l.filterMap id).Nodup := by
        rw [← List.nodup_cons]; simpa using n
      have mem : r ∈ l.filterMap id := by
        rw [List.mem_filterMap]
        exact ⟨some r, e' ▸ List.getElem_mem _, rfl⟩
      have ne : a ≠ r := fun x => n'.1 (x ▸ mem)
      have := empty_erase (l := l) (i := i) (by simpa using h) e' n'.2
      simp only [List.set_cons_succ, List.filterMap_cons_some (f := id) (b := a) rfl, this]
      rw [List.erase_cons_tail (by simpa using ne)]

theorem nodup_of_map {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun m => h.1 (List.mem_map_of_mem m), ih h.2⟩

theorem holds_some {number : Nat} {r : Request} (h : s.holds number = some r) :
    ∃ l : number / each < s.slots.length, s.slots[number / each] = some r := by
  unfold State.holds at h
  split at h
  · rw [Option.join_eq_some_iff, List.getElem?_eq_some_iff] at h
    exact h
  · cases h

theorem slot_pending {i : Nat} {r : Request} (l : i < s.slots.length) (h : s.slots[i] = some r) :
    r ∈ s.pending := by
  unfold State.pending
  rw [List.mem_filterMap]
  exact ⟨some r, h ▸ List.getElem_mem _, rfl⟩

/-- What making a request does. -/
theorem submit_did (s : State) (buffers : List Span) (writable : Nat) :
    ((submit s buffers writable).1 = s ∧
      (submit s buffers writable).2.request buffers writable = none) ∨
    (allowed s.pool buffers writable = true ∧ s.next + 1 < 2 ^ 64 ∧
      (submit s buffers writable).2.request buffers writable =
        some ⟨s.next, buffers, writable⟩ ∧
      (submit s buffers writable).1.pending.Perm (⟨s.next, buffers, writable⟩ :: s.pending) ∧
      (submit s buffers writable).1.next = s.next + 1 ∧
      (submit s buffers writable).1.pool = s.pool ∧
      (submit s buffers writable).1.seen = s.seen ∧
      (submit s buffers writable).1.made < 2 ^ 16) := by
  unfold submit
  split
  next => exact .inl ⟨rfl, rfl⟩
  next =>
    split
    next => exact .inl ⟨rfl, rfl⟩
    next a =>
      split
      next => exact .inl ⟨rfl, rfl⟩
      next i e =>
        split
        next => exact .inl ⟨rfl, rfl⟩
        next n =>
          obtain ⟨l, t, -⟩ := List.findIdx?_eq_some_iff_getElem.mp e
          exact .inr ⟨by simpa using a, by omega, rfl,
            fill_perm l (by simpa using t), rfl, rfl, rfl, Nat.mod_lt _ (by decide)⟩

/-- What a look does. -/
theorem receive_did (s : State) (c : Claim) (n : s.pending.Nodup) :
    ((receive s c).2.completion = none ∧ (receive s c).1.pending = s.pending ∧
      (receive s c).1.seen = s.seen) ∨
    ∃ r ∈ s.pending, (receive s c).2.completion = some (r.ticket, c.length.toNat) ∧
      c.length.toNat ≤ r.writable ∧ (receive s c).1.pending = s.pending.erase r ∧
      (receive s c).1.seen < 2 ^ 16 := by
  unfold receive
  split
  next => exact .inl ⟨rfl, rfl, rfl⟩
  next =>
    split
    next => exact .inl ⟨rfl, rfl, rfl⟩
    next =>
      split
      next => exact .inl ⟨rfl, rfl, rfl⟩
      next r e =>
        obtain ⟨l, t⟩ := holds_some e
        split
        next le =>
          exact .inr ⟨r, slot_pending l t, rfl, le, empty_erase l t n, Nat.mod_lt _ (by decide)⟩
        next => exact .inl ⟨rfl, rfl, rfl⟩

/-- A look changes neither the pool nor the numbers of requests. -/
theorem receive_same (s : State) (c : Claim) : (receive s c).1.pool = s.pool ∧
    (receive s c).1.next = s.next ∧ (receive s c).1.made = s.made := by
  unfold receive
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem fresh_pending (room offered : Nat) (pool : Span) :
    (fresh room offered pool).pending = [] := by
  unfold State.pending fresh
  rw [List.filterMap_eq_nil_iff]
  intro a h
  exact (List.mem_replicate.mp h).2

theorem fresh_good (room offered : Nat) (pool : Span) : Good pool (fresh room offered pool) where
  once := by rw [fresh_pending]; exact .nil
  given := by rw [fresh_pending]; nofun
  some := ⟨Nat.one_ne_zero, show 1 < 2 ^ 64 by decide⟩
  allowed := by rw [fresh_pending]; nofun
  pool := by
    simp only [fresh]
    generalize (if pool.start + pool.length < 2 ^ 64 then sizeFor offered else 0) = z
    by_cases h : z = 0
    · exact .inr (ite_eq_left h)
    · exact .inl (ite_eq_right h)
  counts := ⟨show 0 < 2 ^ 16 by decide, show 0 < 2 ^ 16 by decide⟩

theorem submit_good {pool : Span} (g : Good pool s) (buffers : List Span) (writable : Nat) :
    Good pool (submit s buffers writable).1 := by
  rcases submit_did s buffers writable with ⟨e, -⟩ | ⟨a, lt, -, p, n, q, k, d⟩
  · rw [e]; exact g
  · have mem : ∀ r ∈ (submit s buffers writable).1.pending,
        r = ⟨s.next, buffers, writable⟩ ∨ r ∈ s.pending := fun r h => by
      simpa using p.mem_iff.mp h
    refine ⟨?_, fun r h => ?_, ?_, fun r h => ?_, q ▸ g.pool, k ▸ g.counts.1, d⟩
    · refine (p.map (·.ticket)).nodup_iff.mpr ?_
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, g.once⟩
      obtain ⟨r, hr, e⟩ := List.mem_map.mp h
      exact Nat.lt_irrefl _ (e ▸ (g.given r hr).2)
    · rw [n]
      rcases mem r h with rfl | h
      · exact ⟨g.some.1, Nat.lt_succ_self _⟩
      · exact ⟨(g.given r h).1, Nat.lt_succ_of_lt (g.given r h).2⟩
    · rw [n]; exact ⟨Nat.succ_ne_zero _, lt⟩
    · rw [q]
      rcases mem r h with rfl | h
      · exact a
      · exact g.allowed r h

theorem receive_good {pool : Span} (g : Good pool s) (c : Claim) : Good pool (receive s c).1 := by
  obtain ⟨p, n, d⟩ := receive_same s c
  have sub : (receive s c).1.pending.Sublist s.pending ∧ (receive s c).1.seen < 2 ^ 16 := by
    rcases receive_did s c (nodup_of_map g.once) with ⟨-, e, k⟩ | ⟨r, -, -, -, e, k⟩
    · exact ⟨e ▸ List.Sublist.refl _, k ▸ g.counts.1⟩
    · exact ⟨e ▸ List.erase_sublist, k⟩
  exact ⟨g.once.sublist (sub.1.map _), fun r h => n ▸ g.given r (sub.1.subset h), n ▸ g.some,
    fun r h => p ▸ g.allowed r (sub.1.subset h), p ▸ g.pool, sub.2, d ▸ g.counts.2⟩

/-- The specification as a machine, with room for so many slots. -/
def model (room : Nat) : Machine where
  State := State
  start pool s := ∃ offered, s = fresh room offered pool
  submit s buffers writable :=
    ((submit s buffers writable).1, (submit s buffers writable).2.request buffers writable)
  receive s c := ((receive s c).1, (receive s c).2.completion)
  pending := State.pending
  next := State.next

theorem reach_good {room : Nat} {pool : Span} {s : State}
    (h : Reachable ((model room).start pool) (model room).step s) : Good pool s := by
  induction h with
  | start e => obtain ⟨offered, rfl⟩ := e; exact fresh_good _ _ _
  | step use _ ih =>
    rcases use with ⟨buffers, writable⟩ | c
    · exact submit_good ih buffers writable
    · exact receive_good ih c

theorem model_kept (room : Nat) : Promise (model room) where
  starts_empty := by rintro pool _ ⟨offered, rfl⟩; exact fresh_pending _ _ _
  accepts_own_once := by
    intro pool s c ticket length r h
    rcases receive_did s c (nodup_of_map (reach_good r).once) with ⟨e, -⟩ | ⟨q, hq, e, le, p, -⟩
    · rw [show (receive s c).2.completion = some (ticket, length) from h] at e; cases e
    · rw [show (receive s c).2.completion = some (ticket, length) from h] at e
      cases e
      exact ⟨q, hq, rfl, le, p⟩
  refused_unchanged := by
    intro pool s r
    refine ⟨fun c h => ?_, fun buffers writable h => ?_⟩
    · rcases receive_did s c (nodup_of_map (reach_good r).once) with ⟨-, e, -⟩ | ⟨q, -, e, -⟩
      · exact e
      · rw [show (receive s c).2.completion = none from h] at e; cases e
    · rcases submit_did s buffers writable with ⟨e, -⟩ | ⟨-, -, e, -⟩
      · exact congrArg State.pending e
      · rw [show (submit s buffers writable).2.request buffers writable = none from h] at e
        cases e
  submits := by
    intro pool s buffers writable q r h
    rcases submit_did s buffers writable with ⟨-, e⟩ | ⟨a, -, e, p, n, -⟩
    · rw [show (submit s buffers writable).2.request buffers writable = some q from h] at e
      cases e
    · rw [show (submit s buffers writable).2.request buffers writable = some q from h] at e
      cases e
      refine ⟨rfl, rfl, ?_, Nat.le_refl _, ?_, p⟩
      · simp only [allowed, decide_eq_true_eq] at a
        obtain ⟨-, -, -, -, k, -, rfl⟩ := a
        have := congrArg total (List.take_append_drop k buffers)
        simp only [total, List.map_append, List.sum_append_nat] at this
        unfold total; omega
      · exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) n.symm
  tickets_differ := by
    intro pool s r
    have g := reach_good r
    refine ⟨g.once, fun q h => (g.given q h).2, fun use => ?_⟩
    rcases use with ⟨buffers, writable⟩ | c
    · rcases submit_did s buffers writable with ⟨e, -⟩ | ⟨-, -, -, -, n, -⟩
      · exact Nat.le_of_eq (congrArg State.next e.symm)
      · exact Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq n.symm)
    · exact Nat.le_of_eq (receive_same s c).2.1.symm
  buffers_in_pool := by
    intro pool s r q hq b hb
    have g := reach_good r
    have a := g.allowed q hq
    simp only [allowed, decide_eq_true_eq, List.all_eq_true, inPool] at a
    have := a.2.2.1 b hb
    rcases g.pool with e | e <;> rw [e] at this
    · exact this.2
    · simp only at this; omega

end LeanBoot.Spec.Virtqueue

-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Virtqueue

/-!
Prints the lives of virtio queues, made from a fixed seed, with what the specification answers to
each call, as decimal numbers. `src/queue.rs` reads them.

Most of what the backend says is right, and the rest is close to it, since one wrong completion
ends a life.
-/

open LeanBoot LeanBoot.Virtqueue LeanBoot.Spec.Virtqueue

deriving instance Inhabited for Span

/-- The next number of a fixed sequence. -/
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- Random numbers, and the lines printed so far. -/
abbrev Make := StateM (UInt64 × Array String)

/-- A number below `bound`. -/
def below (bound : Nat) : Make Nat := do
  modify fun (s, l) => (next s, l)
  return ((← get).1 >>> 24).toNat % bound

/-- Prints numbers. -/
def print (values : List Nat) : Make Unit :=
  modify fun (s, l) => (s, l.push (" ".intercalate (values.map toString)))

/-- An answer as the core gives it. -/
def reply : Answer → List Nat
  | .sent slot ticket words place index =>
    [0, ticket, slot] ++ words.flatMap (fun (a, b) => [a, b]) ++ [place, index]
  | .done slot ticket length => [0, ticket, slot, length]
  | .nothing => [1]
  | .refused => [2]
  | .full => [3]
  | .broken => [4]

/-- A buffer, mostly inside the pool. -/
def someBuffer (pool : Span) : Make Span := do
  match ← below 24 with
  | 0 => return ⟨pool.start + pool.length - 1, 2⟩
  | 1 => return ⟨pool.start - 1, 1⟩
  | 2 => return ⟨pool.start, 0⟩
  | 3 => return ⟨pool.start, pool.length⟩
  | 4 => return ⟨2 ^ 64 - 1, 2 ^ 64 - 1⟩
  | _ =>
    let start ← below pool.length
    return ⟨pool.start + start, 1 + (← below (pool.length - start))⟩

/-- A request, as its numbers and as the specification has it. -/
def someRequest (pool : Span) : Make (List Nat × List Span × Nat) := do
  let (rare, few, usual) := (← below 12, ← below 2, ← below 3)
  let n := if rare = 0 then few * 4 else 1 + usual
  let mut buffers := []
  for _ in [0:n] do buffers := (← someBuffer pool) :: buffers
  let writable := total (buffers.drop (← below (n + 1)))
  let writable := if (← below 16) = 0 then min writable 9 + 1 else min writable (2 ^ 64 - 1)
  let words := buffers.flatMap fun b => [b.start, b.length]
  return ([1, n] ++ words ++ [writable], buffers, writable)

/-- What a backend writes, and `wrong` says how often it is not right. -/
def someClaim (wrong : Nat) (s : State) : Make Claim := do
  let held := (List.range s.slots.length).filter fun i => s.slots[i]?.join.isSome
  let pick ← below (max held.length 1)
  let slot := held[pick]?.getD 0
  let writable := (s.slots[slot]?.join.map (·.writable)).getD 0
  let index := (s.seen + if held.isEmpty then 0 else 1) % 2 ^ 16
  let part ← below (writable + 1)
  let length := if (← below 2) = 0 then writable else part
  if (← below wrong) ≠ 0 then
    return ⟨index.toUInt16, (3 * slot).toUInt32, length.toUInt32⟩
  let odd := #[0, 1, 2 ^ 32 - 1, 2 ^ 31, 3 * s.slots.length, 3 * slot + 1, 3 * (slot + 1), 3 * slot]
  return ⟨#[index, s.seen, index + 1, s.seen + 32768, 65535][← below 5]!.toUInt16,
    odd[← below odd.size]!.toUInt32, #[length, writable, writable + 1, 2 ^ 32 - 1][← below 4]!.toUInt32⟩

/-- One life. -/
def life (long : Bool) : Make Unit := do
  let pools : Array Span :=
    #[⟨4096, 4096⟩, ⟨2 ^ 30, 2 ^ 33⟩, ⟨2 ^ 64 - 4096, 4095⟩, ⟨2 ^ 64 - 4096, 4096⟩]
  let room := #[1, 6, most][← below 3]!
  let offered := #[0, 3, 4, 5, 8, 17, 32, 64, 1024, 2 ^ 32 - 1][← below 10]!
  let pool := pools[← below 4]!
  let (room, offered, pool) := if long then (most, 64, ⟨2 ^ 30, 2 ^ 16⟩) else (room, offered, pool)
  let mut s := fresh room offered pool
  print [0, room, offered, pool.start, pool.length, s.size]
  if s.size ≠ 0 then
    -- The indexes of a long life go past 2^16.
    if long then
      print [5, 65500]
      for _ in [0:65500] do
        s := (submit s [⟨pool.start, 1⟩] 0).1
        s := (receive s ⟨(s.seen + 1).toUInt16, 0, 0⟩).1
    for _ in [0:90] do
      if (← below 2) = 0 then
        let (words, buffers, writable) ← someRequest pool
        let (s', answer) := submit s buffers writable
        print (words ++ reply answer ++ [s'.seen, s'.look])
        s := s'
      else
        let c ← someClaim (if long then 200 else 30) s
        let (s', answer) := receive s c
        print ([2, c.index.toNat, c.descriptor.toNat, c.length.toNat] ++ reply answer ++
          [s'.seen, s'.look])
        s := s'
  print [6]

/-- Prints the lives. The first is a long one. -/
def main : IO Unit := do
  let mut tasks := #[]
  let mut seed : UInt64 := 20261225
  for i in [0:160] do
    seed := next seed
    let mine := seed
    tasks := tasks.push (Task.spawn fun _ => ((life (i = 0)).run (mine, #[])).2.2)
  for task in tasks do
    for text in task.get do IO.println text
  IO.println "7"

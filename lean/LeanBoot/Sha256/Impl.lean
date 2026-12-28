-- SPDX-License-Identifier: MIT
import LeanBoot.Text.Impl
import LeanSha256.Hash.Impl

/-!
# SHA-256: the code that runs

The functions on pairs of words come from the library `LeanSha256`, which Odo uses too (decision D79). Two 32-bit words
travel in one 64-bit word, the first in its high half, so a function can return both words that a round makes. The
hash value is four such pairs: `a` with `e`, `b` with `f`, `c` with `g` and `d` with `h`.

The loops around them are here, and take a message in pieces of any length. `LeanBoot.Sha256.Refinement` proves that
this answers what `LeanBoot.Sha256.Spec` says.
-/

namespace LeanBoot.Core.Sha256

open LeanSha256.Core (add output)

/-- The library's `expand`, compiled once here. There it is inlined at each use. -/
def expand (p8 p7 p4 p3 p1 : UInt64) : UInt64 := LeanSha256.Core.expand p8 p7 p4 p3 p1

/-- The library's `round`, compiled once here. There it is inlined at each use. -/
def round (ae bf cg dh t scheduled : UInt64) : UInt64 :=
  LeanSha256.Core.round ae bf cg dh t scheduled

/-! ## A message in pieces

Words 0 to 3 hold the hash value, 4 to 11 the block that is being filled, with zeros after its last
byte, and 12 the length so far. While a block is worked on, words 13 to 16 hold the working
variables, and words 4 to 11 the last eight pairs of the schedule. -/

variable {n w : UInt64}

open Mem (word put)

theorem masked (x : UInt64) : (x &&& 31).toNat < 32 := by
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- Word `i` modulo 32. -/
@[inline] def load (m : @& Mem w) (i : UInt64) : UInt64 := word m (i &&& 31) (masked i)

/-- Stores at word `i` modulo 32. -/
@[inline] def store (m : Mem w) (i v : UInt64) : Mem w := put m (i &&& 31) v (masked i)

/-- Step `k` of 32 on a block: two rounds, and the next pair of the schedule. The last eight steps need
no new pair. The working variables stay where they are, so every other step finds them exchanged. -/
@[inline] def step (k : UInt64) (m : Mem w) : Mem w :=
  let near : UInt64 := 13 + (k &&& 1) * 2
  let far : UInt64 := 15 - (k &&& 1) * 2
  let ae := load m near
  let bf := load m (near + 1)
  let cg := load m far
  let p0 := load m (4 + (k &&& 7))
  let one := round ae bf cg (load m (far + 1)) (2 * k) p0
  let m := store m far (round one ae bf cg (2 * k + 1) p0)
  let m := store m (far + 1) one
  if k < 24 then
    store m (4 + (k &&& 7)) (expand p0 (load m (4 + (k + 1 &&& 7))) (load m (4 + (k + 4 &&& 7)))
      (load m (4 + (k + 5 &&& 7))) (load m (4 + (k + 7 &&& 7))))
  else m

/-- Adds the working variables to the hash value, and empties the block. -/
@[inline] def settle (m : Mem w) : Mem w :=
  let m := put m 0 (add (word m 13) (word m 0))
  let m := put m 1 (add (word m 14) (word m 1))
  let m := put m 2 (add (word m 15) (word m 2))
  let m := put m 3 (add (word m 16) (word m 3))
  let m := put m 4 0
  let m := put m 5 0
  let m := put m 6 0
  let m := put m 7 0
  let m := put m 8 0
  let m := put m 9 0
  let m := put m 10 0
  put m 11 0

/-- Has the working variables start as the hash value. -/
@[inline] def ready (m : Mem w) : Mem w :=
  let m := put m 13 (word m 0)
  let m := put m 14 (word m 1)
  let m := put m 15 (word m 2)
  put m 16 (word m 3)

/-- The 64 rounds, two at a time. -/
@[inline] def turns (m : Mem w) : Mem w := loop 32 0 m fun k m => .again (k + 1) (step k m)

/-- The next hash value, from this one and the block. The block is empty afterwards. -/
def compress (m : Mem w) : Mem w := settle (turns (ready m))

/-- Puts a byte at place `p` of the block, where a zero is. -/
@[inline] def place (m : Mem w) (p b : UInt64) : Mem w :=
  let i := (4 : UInt64) + (p >>> 3)
  store m i (load m i + b <<< (56 - 8 * (p &&& 7)))

/-- Eight bytes of the input as one number, the first in the highest place. -/
@[inline] def eight (t : @& Input n) (i : UInt64) : UInt64 :=
  t.at i <<< 56 + t.at (i + 1) <<< 48 + t.at (i + 2) <<< 40 + t.at (i + 3) <<< 32 +
    t.at (i + 4) <<< 24 + t.at (i + 5) <<< 16 + t.at (i + 6) <<< 8 + t.at (i + 7)

/-- Takes one byte, or eight if they fill a word. -/
def update (t : @& Input n) (m : Mem w) : Mem w :=
  loop n 0 m fun i m =>
    if i < n then
      let length := word m 12
      let p := length &&& 63
      if p &&& 7 = 0 ∧ 8 ≤ n - i then
        let m := put (store m ((4 : UInt64) + (p >>> 3)) (eight t i)) 12 (length + 8)
        if p = 56 then .again (i + 8) (compress m) else .again (i + 8) m
      else
        let m := put (place m p (t.at i)) 12 (length + 1)
        if p = 63 then .again (i + 1) (compress m) else .again (i + 1) m
    else .stop m

/-- Puts in what the standard has after a message, and leaves the hash in words 0 to 3. -/
def finish (m : Mem w) : Mem w :=
  let length := word m 12
  let p := length &&& 63
  let m := place m p 0x80
  let m := if 56 ≤ p then compress m else m
  let m := compress (put m 11 (length <<< 3))
  let ae := word m 0
  let bf := word m 1
  let cg := word m 2
  let dh := word m 3
  let m := put m 0 (output ae bf 0)
  let m := put m 1 (output cg dh 0)
  let m := put m 2 (output ae bf 1)
  put m 3 (output cg dh 1)

/-- Starts a message. -/
@[export lean_boot_sha256_start]
def startCall (w : UInt64) (m : Mem w) : Mem w :=
  let m := put m 0 0x6a09e667510e527f
  let m := put m 1 0xbb67ae859b05688c
  let m := put m 2 0x3c6ef3721f83d9ab
  let m := put m 3 0xa54ff53a5be0cd19
  let m := put m 4 0
  let m := put m 5 0
  let m := put m 6 0
  let m := put m 7 0
  let m := put m 8 0
  let m := put m 9 0
  let m := put m 10 0
  let m := put m 11 0
  put m 12 0

/-- Goes on with `n` more bytes of the message. -/
@[export lean_boot_sha256_update]
def updateCall (n w : UInt64) (t : Input n) (m : Mem w) : Mem w := Mem.after t (update t m)

/-- Ends the message. -/
@[export lean_boot_sha256_finish]
def finishCall (w : UInt64) (m : Mem w) : Mem w := finish m

end LeanBoot.Core.Sha256

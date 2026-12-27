-- SPDX-License-Identifier: MIT
import LeanBoot.Text.Impl

/-!
# SHA-256: the code that runs

The functions on pairs are Odo's (decision D63), Copyright (c) 2026 Adam Hall, under the same
license. Two 32-bit words travel in one 64-bit word, the first in its high half, so a
function can return both words that a round makes. The hash value is four such pairs: `a` with `e`,
`b` with `f`, `c` with `g` and `d` with `h`.

Odo has the loops around them in Rust and takes a message in one piece. Here they are in Lean, and
take it in pieces of any length. `LeanBoot.Sha256.Refinement` proves that this answers what
`LeanBoot.Sha256.Spec` says.
-/

namespace LeanBoot.Core.Sha256

/-- A pair, from its words. -/
@[inline] def pair (first second : UInt32) : UInt64 :=
  (first.toUInt64 <<< 32) + second.toUInt64

/-- A pair's first word. -/
@[inline] def first (p : UInt64) : UInt32 := (p >>> 32).toUInt32

/-- A pair's second word. -/
@[inline] def second (p : UInt64) : UInt32 := p.toUInt32

/-- `x` rotated right by `n`. -/
@[inline] def rotr (x n : UInt32) : UInt32 := x >>> n ||| x <<< (32 - n)

/-- The constant of round `t`.  The compiler makes a table of it. -/
@[inline] def constant (t : UInt64) : UInt32 :=
  if t == 0 then 0x428a2f98 else if t == 1 then 0x71374491
  else if t == 2 then 0xb5c0fbcf else if t == 3 then 0xe9b5dba5
  else if t == 4 then 0x3956c25b else if t == 5 then 0x59f111f1
  else if t == 6 then 0x923f82a4 else if t == 7 then 0xab1c5ed5
  else if t == 8 then 0xd807aa98 else if t == 9 then 0x12835b01
  else if t == 10 then 0x243185be else if t == 11 then 0x550c7dc3
  else if t == 12 then 0x72be5d74 else if t == 13 then 0x80deb1fe
  else if t == 14 then 0x9bdc06a7 else if t == 15 then 0xc19bf174
  else if t == 16 then 0xe49b69c1 else if t == 17 then 0xefbe4786
  else if t == 18 then 0x0fc19dc6 else if t == 19 then 0x240ca1cc
  else if t == 20 then 0x2de92c6f else if t == 21 then 0x4a7484aa
  else if t == 22 then 0x5cb0a9dc else if t == 23 then 0x76f988da
  else if t == 24 then 0x983e5152 else if t == 25 then 0xa831c66d
  else if t == 26 then 0xb00327c8 else if t == 27 then 0xbf597fc7
  else if t == 28 then 0xc6e00bf3 else if t == 29 then 0xd5a79147
  else if t == 30 then 0x06ca6351 else if t == 31 then 0x14292967
  else if t == 32 then 0x27b70a85 else if t == 33 then 0x2e1b2138
  else if t == 34 then 0x4d2c6dfc else if t == 35 then 0x53380d13
  else if t == 36 then 0x650a7354 else if t == 37 then 0x766a0abb
  else if t == 38 then 0x81c2c92e else if t == 39 then 0x92722c85
  else if t == 40 then 0xa2bfe8a1 else if t == 41 then 0xa81a664b
  else if t == 42 then 0xc24b8b70 else if t == 43 then 0xc76c51a3
  else if t == 44 then 0xd192e819 else if t == 45 then 0xd6990624
  else if t == 46 then 0xf40e3585 else if t == 47 then 0x106aa070
  else if t == 48 then 0x19a4c116 else if t == 49 then 0x1e376c08
  else if t == 50 then 0x2748774c else if t == 51 then 0x34b0bcb5
  else if t == 52 then 0x391c0cb3 else if t == 53 then 0x4ed8aa4a
  else if t == 54 then 0x5b9cca4f else if t == 55 then 0x682e6ff3
  else if t == 56 then 0x748f82ee else if t == 57 then 0x78a5636f
  else if t == 58 then 0x84c87814 else if t == 59 then 0x8cc70208
  else if t == 60 then 0x90befffa else if t == 61 then 0xa4506ceb
  else if t == 62 then 0xbef9a3f7
  else 0xc67178f2

/-- The next pair of the schedule, from the pairs 8, 7, 4, 3 and 1 before it. -/
def expand (p8 p7 p4 p3 p1 : UInt64) : UInt64 :=
  let sigma0 := fun x => rotr x 7 ^^^ rotr x 18 ^^^ x >>> 3
  let sigma1 := fun x => rotr x 17 ^^^ rotr x 19 ^^^ x >>> 10
  pair (sigma1 (first p1) + second p4 + sigma0 (second p8) + first p8)
    (sigma1 (second p1) + first p3 + sigma0 (first p7) + second p8)

/-- Round `t` on the hash value's pairs, with the schedule's pair that holds
word `t`.  The answer is the new first pair. -/
def round (ae bf cg dh t scheduled : UInt64) : UInt64 :=
  let a := first ae
  let b := first bf
  let c := first cg
  let e := second ae
  let f := second bf
  let g := second cg
  let w := if t &&& 1 == 0 then first scheduled else second scheduled
  let t1 := second dh + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + (g ^^^ (e &&& (f ^^^ g))) +
    constant t + w
  let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ||| (c &&& (a ||| b)))
  pair (t1 + t2) (first dh + t1)

/-- Two pairs added, word by word. -/
@[inline] def add (p q : UInt64) : UInt64 := pair (first p + first q) (second p + second q)

/-- A word's bytes in the opposite order. -/
@[inline] def reverse (w : UInt32) : UInt32 :=
  w <<< 24 + (w >>> 8) <<< 24 >>> 8 + (w >>> 16) <<< 24 >>> 16 + w >>> 24

/-- Eight bytes of the hash as the processor stores them, from the pairs that
they are in.  `half` is 0 for the pairs' first words and 1 for their
second. -/
@[inline] def output (p q half : UInt64) : UInt64 :=
  if half == 0 then pair (reverse (first q)) (reverse (first p))
  else pair (reverse (second q)) (reverse (second p))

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

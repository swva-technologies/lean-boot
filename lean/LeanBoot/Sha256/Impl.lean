-- SPDX-License-Identifier: MIT
import LeanBoot.Text.Impl
import LeanSha256.Hash.Impl

/-!
# SHA-256: the code that runs

The 64 rounds on a block come from the library `LeanSha256`, which Odo uses too (decision D79). They are written out
one after the other, with no loop, and keep all that they work on in registers. In memory two 32-bit words share one
64-bit word, the first in its high half. The hash value is four such pairs: `a` with `e`, `b` with `f`, `c` with `g`
and `d` with `h`.

The loops around them are here, and take a message in pieces of any length. `LeanBoot.Sha256.Refinement` proves that
this answers what `LeanBoot.Sha256.Spec` says.
-/

namespace LeanBoot.Core.Sha256

open LeanSha256.Core (pair output)

/-! ## A message in pieces

Words 0 to 3 hold the hash value, 4 to 11 the block that is being filled, with zeros after its last
byte, and 12 the length so far. Words 13 to 16 are not used. -/

variable {n w : UInt64}

open Mem (word put)

theorem masked (x : UInt64) : (x &&& 31).toNat < 32 := by
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- Word `i` modulo 32. -/
@[inline] def load (m : @& Mem w) (i : UInt64) : UInt64 := word m (i &&& 31) (masked i)

/-- Stores at word `i` modulo 32. -/
@[inline] def store (m : Mem w) (i v : UInt64) : Mem w := put m (i &&& 31) v (masked i)

/-- The next hash value, from this one and the block. The block is empty afterwards. -/
def compress (m : Mem w) : Mem w :=
  let s := LeanSha256.Core.compressPairs (word m 0) (word m 1) (word m 2) (word m 3) (word m 4) (word m 5) (word m 6)
    (word m 7) (word m 8) (word m 9) (word m 10) (word m 11)
  let m := put m 0 (pair s.a s.e)
  let m := put m 1 (pair s.b s.f)
  let m := put m 2 (pair s.c s.g)
  let m := put m 3 (pair s.d s.h)
  let m := put m 4 0
  let m := put m 5 0
  let m := put m 6 0
  let m := put m 7 0
  let m := put m 8 0
  let m := put m 9 0
  let m := put m 10 0
  put m 11 0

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

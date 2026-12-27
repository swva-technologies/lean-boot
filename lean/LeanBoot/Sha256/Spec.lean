-- SPDX-License-Identifier: MIT

/-!
# SHA-256: what the core must answer

The hash function of FIPS 180-4, for messages that are whole bytes. Section numbers are that
document's. This is Odo's specification (decision D63), Copyright (c) 2026 Adam Hall, under the
same license. New here are `absorbed`, which `digest` is written with, and `progress`, since
this core takes a message in pieces.

The standard has no hash for a message of 2^61 bytes or more. Here it has one, with the length
modulo 2^64 bits, and nothing that the firmware hashes is so long.

`LeanBoot.Sha256.Theorems` checks the two tables against the way the standard defines them, so no
digit rests on copying.
-/

namespace LeanBoot.Spec.Sha256

/-! ## Functions (sections 3.2 and 4.1.2) -/

/-- `x` rotated right by `n`, for `n` from 1 to 31. -/
@[inline] def rotr (x n : UInt32) : UInt32 := x >>> n ||| x <<< (32 - n)

/-- Each bit of `x` chooses a bit of `y` or of `z`. -/
@[inline] def ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)

/-- Each bit is the majority of three. -/
@[inline] def maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- The function `Σ₀`. -/
@[inline] def bigSigma0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22

/-- The function `Σ₁`. -/
@[inline] def bigSigma1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25

/-- The function `σ₀`. -/
@[inline] def smallSigma0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ x >>> 3

/-- The function `σ₁`. -/
@[inline] def smallSigma1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ x >>> 10

/-! ## Constants (sections 4.2.2 and 5.3.3) -/

/-- The constant of each round. -/
def constants : List UInt32 := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The eight working variables, and the eight words of a hash value. -/
structure State where
  /-- The first word. -/
  a : UInt32
  /-- The second word. -/
  b : UInt32
  /-- The third word. -/
  c : UInt32
  /-- The fourth word. -/
  d : UInt32
  /-- The fifth word. -/
  e : UInt32
  /-- The sixth word. -/
  f : UInt32
  /-- The seventh word. -/
  g : UInt32
  /-- The eighth word. -/
  h : UInt32
  deriving DecidableEq, Repr

/-- The words in order. -/
def State.words (s : State) : List UInt32 := [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]

/-- The hash value every message starts from. -/
def initial : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-- The primes below `n`. -/
def primesBelow (n : Nat) : List Nat :=
  (List.range n).filter fun p => 2 ≤ p && (List.range p).all fun d => d < 2 || p % d != 0

/-! ## Padding (sections 5.1.1 and 5.2.1) -/

/-- Byte `i` of the 8 that hold `n`, the highest first. -/
def lengthByte (n i : Nat) : UInt8 := UInt8.ofNat (n / 2 ^ (8 * (7 - i)))

/-- The message, a 1 bit, the fewest zeros that make whole blocks of 64 bytes,
and the message's length in bits, in 8 bytes. -/
def pad (message : List UInt8) : List UInt8 :=
  message ++ [0x80] ++ List.replicate ((119 - message.length % 64) % 64) 0 ++
    (List.range 8).map (lengthByte (8 * message.length))

/-- The 32-bit word whose first byte is at `at_`, the highest byte first. -/
def wordAt (bytes : List UInt8) (at_ : Nat) : UInt32 :=
  let byte := fun i => (bytes.getD (at_ + i) 0).toNat
  UInt32.ofNat (byte 0 * 2 ^ 24 + byte 1 * 2 ^ 16 + byte 2 * 2 ^ 8 + byte 3)

/-! ## The hash (section 6.2.2) -/

/-- The first `n` words of a block's schedule, from its 16 words. -/
def schedule (block : Nat → UInt32) : Nat → Array UInt32
  | 0 => #[]
  | t + 1 =>
    let w := schedule block t
    w.push (if t < 16 then block t else
      smallSigma1 (w.getD (t - 2) 0) + w.getD (t - 7) 0 + smallSigma0 (w.getD (t - 15) 0) +
        w.getD (t - 16) 0)

/-- One round, with its constant `k` and its word `w` of the schedule. -/
def round (s : State) (k w : UInt32) : State :=
  let t1 := s.h + bigSigma1 s.e + ch s.e s.f s.g + k + w
  let t2 := bigSigma0 s.a + maj s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

/-- The words of two hash values added. -/
def State.add (s t : State) : State :=
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d, s.e + t.e, s.f + t.f, s.g + t.g, s.h + t.h⟩

/-- The next hash value, from this one and a block. -/
def compress (s : State) (block : Nat → UInt32) : State :=
  let w := schedule block 64
  ((List.range 64).foldl (fun s t => round s (constants.getD t 0) (w.getD t 0)) s).add s

/-- The hash value after the first `n` blocks of 64 bytes. Bytes past the end are 0. -/
def absorbed (bytes : List UInt8) (n : Nat) : State :=
  (List.range n).foldl (fun s i => compress s fun t => wordAt bytes (64 * i + 4 * t)) initial

/-- The hash of a message. -/
def digest (message : List UInt8) : State :=
  absorbed (pad message) ((pad message).length / 64)

/-- The 32 bytes of a hash, each word's highest byte first. -/
def State.bytes (s : State) : List UInt8 :=
  s.words.flatMap fun w => (List.range 4).map fun i => UInt8.ofNat (w.toNat / 2 ^ (8 * (3 - i)))

/-- Bytes `8 i` to `8 i + 7` of a hash in one word, the first in its lowest place, as the
processor stores it. -/
def State.word (s : State) (i : Nat) : UInt64 :=
  UInt64.ofNat (((s.bytes.drop (8 * i)).take 8).foldr (fun b n => b.toNat + 256 * n) 0)

/-! ## A message in pieces -/

/-- Two words in one, the first in its high half. -/
def both (first second : UInt32) : UInt64 := (first.toUInt64 <<< 32) + second.toUInt64

/-- What the core remembers of the message so far, in 13 words. The first four are the hash value of
its whole blocks: `a` with `e`, `b` with `f`, `c` with `g` and `d` with `h`. The next eight are the
bytes after them, with zeros up to the end of the block, and the last is the message's length. -/
def progress (message : List UInt8) : List UInt64 :=
  let whole := message.length / 64
  let s := absorbed message whole
  [both s.a s.e, both s.b s.f, both s.c s.g, both s.d s.h] ++
    ((List.range 8).map fun j => both (wordAt message (64 * whole + 8 * j))
      (wordAt message (64 * whole + 8 * j + 4))) ++
    [UInt64.ofNat message.length]

end LeanBoot.Spec.Sha256

-- SPDX-License-Identifier: MIT
import LeanSha256.Hash.Spec

/-!
# SHA-256: what the core must answer

The hash function itself is specified in the library `LeanSha256`, which Odo uses too (decision D77). Here is what
this core adds, since it takes a message in pieces.

The standard has no hash for a message of 2^61 bytes or more. The specification has one, with the length
modulo 2^64 bits, and nothing that the firmware hashes is so long.
-/

namespace LeanBoot.Spec.Sha256

open LeanSha256.Spec (absorbed wordAt)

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

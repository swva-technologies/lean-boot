-- SPDX-License-Identifier: MIT
import LeanBoot.Sha256.Impl

/-!
# Signatures: the code that runs

The functions of SHA-256 are those of the core for it, with their words 0 to 16. The other words are:

| Words | Hold |
|---|---|
| 17 to 20 | the hash value after the first block, which is the same for each hash of a tree |
| 21 and 22 | what the next layer signs |
| 23 and 24 | what is worked on, and the answer of each hash |
| 25 to 28 | what the message chooses |
| 29 and 30 | the root that the key has |
| 31 | the sum of the digits |
| from 32 | the ends of the chains, or the roots of the trees, two words for each |

A hash is in words as SHA-256 leaves it: 8 bytes in each, the first in the lowest place.
-/

namespace LeanBoot.Core.SlhDsa

variable {n w : UInt64}

open Mem (word put)
open Sha256 (place compress finish startCall)

/-! ## Hashes -/

/-- Goes on with one byte. -/
def byte (m : Mem w) (b : UInt64) : Mem w :=
  let length := word m 12
  let p := length &&& 63
  let m := put (place m p b) 12 (length + 1)
  if p = 63 then compress m else m

/-- Goes on with the 8 bytes of a word, the lowest first. -/
def feed (m : Mem w) (v : UInt64) : Mem w :=
  let m := byte m (v &&& 255)
  let m := byte m (v >>> 8 &&& 255)
  let m := byte m (v >>> 16 &&& 255)
  let m := byte m (v >>> 24 &&& 255)
  let m := byte m (v >>> 32 &&& 255)
  let m := byte m (v >>> 40 &&& 255)
  let m := byte m (v >>> 48 &&& 255)
  byte m (v >>> 56 &&& 255)

/-- Goes on with the 4 lowest bytes of a word, the highest first. -/
def four (m : Mem w) (v : UInt64) : Mem w :=
  let m := byte m (v >>> 24 &&& 255)
  let m := byte m (v >>> 16 &&& 255)
  let m := byte m (v >>> 8 &&& 255)
  byte m (v &&& 255)

/-- Starts a hash that begins with the seed and an address. -/
def start (m : Mem w) (layer tree kind pair second third : UInt64) : Mem w :=
  let m := put m 0 (word m 17)
  let m := put m 1 (word m 18)
  let m := put m 2 (word m 19)
  let m := put m 3 (word m 20)
  let m := put m 4 0
  let m := put m 5 0
  let m := put m 6 0
  let m := put m 7 0
  let m := put m 8 0
  let m := put m 9 0
  let m := put m 10 0
  let m := put m 11 0
  let m := put m 12 64
  let m := byte m (layer &&& 255)
  let m := four m (tree >>> 32)
  let m := four m tree
  let m := byte m (kind &&& 255)
  let m := four m pair
  let m := four m second
  four m third

/-- Ends a hash, and takes its first 16 bytes. -/
def close (m : Mem w) : Mem w :=
  let m := finish m
  let m := put m 23 (word m 0)
  put m 24 (word m 1)

/-- Hashes what is worked on. -/
def once (m : Mem w) (layer tree kind pair second third : UInt64) : Mem w :=
  let m := start m layer tree kind pair second third
  let m := feed m (word m 23)
  close (feed m (word m 24))

/-! ## The words from 32 on, and the signature -/

/-- Word `i`, or 0 if there is none. -/
@[inline] def look (m : @& Mem w) (i : UInt64) : UInt64 :=
  if h : i < w then m.get i (UInt64.lt_iff_toNat_lt.mp h) else 0

/-- Stores at word `i`, if there is one. -/
@[inline] def keep (m : Mem w) (i v : UInt64) : Mem w :=
  if h : i < w then m.set i v (UInt64.lt_iff_toNat_lt.mp h) else m

/-- Eight bytes of the input as a word, the first in the lowest place. -/
def long (t : @& Input n) (i : UInt64) : UInt64 := t.word i + t.word (i + 4) * 4294967296

/-- Works on part `i` of the signature next. -/
def take (t : @& Input n) (m : Mem w) (i : UInt64) : Mem w :=
  let m := put m 23 (long t (16 * i))
  put m 24 (long t (16 * i + 8))

/-- Remembers what is worked on as number `i` of the ends or roots. -/
def remember (m : Mem w) (i : UInt64) : Mem w :=
  let m := keep m (32 + 2 * i) (word m 23)
  keep m (33 + 2 * i) (word m 24)

/-- Hashes the first `count` words of those that are remembered. -/
def gather (m : Mem w) (count layer tree kind pair : UInt64) : Mem w :=
  let m := start m layer tree kind pair 0 0
  let m := loop count 0 m fun i m => .again (i + 1) (feed m (look m (32 + i)))
  close m

/-! ## Chains and trees -/

/-- Goes along a chain. -/
def chain (m : Mem w) (layer tree leaf number first : UInt64) : Mem w :=
  loop (15 - first) first m fun k m => .again (k + 1) (once m layer tree 0 leaf number k)

/-- Digit `i` of the 32 of what is signed. -/
def nibble (m : @& Mem w) (i : UInt64) : UInt64 :=
  let v := if i < 16 then word m 21 else word m 22
  v >>> (((i &&& 15) ^^^ 1) * 4) &&& 15

/-- Digit `i` of all 35. -/
def digit (m : @& Mem w) (i : UInt64) : UInt64 :=
  if i < 32 then nibble m i else word m 31 >>> ((34 - i) * 4) &&& 15

/-- Sums up what the 32 digits leave. -/
def sum (m : Mem w) : Mem w :=
  loop 32 0 (put m 31 0) fun i m => .again (i + 1) (put m 31 (word m 31 + (15 - nibble m i)))

/-- Climbs from a leaf to the root. The neighbours are the parts of the signature from `first` on. -/
def climb (t : @& Input n) (m : Mem w) (height first layer tree kind pair index : UInt64) : Mem w :=
  loop height 0 m fun k m =>
    let m := start m layer tree kind pair (k + 1) (index >>> (k + 1))
    let x := long t (16 * (first + k))
    let y := long t (16 * (first + k) + 8)
    let m := if index >>> k &&& 1 = 0 then
        let m := feed m (word m 23)
        let m := feed m (word m 24)
        feed (feed m x) y
      else
        let m := feed (feed m x) y
        let m := feed m (word m 23)
        feed m (word m 24)
    .again (k + 1) (close m)

/-- Byte `i` of what the message chooses. -/
def picked (m : @& Mem w) (i : UInt64) : UInt64 :=
  let v := if i < 8 then word m 25 else if i < 16 then word m 26 else if i < 24 then word m 27
    else word m 28
  v >>> ((i &&& 7) * 8) &&& 255

/-- The leaf that the message chooses in tree `i` of the 14, counted through all of them. -/
def choice (m : @& Mem w) (i : UInt64) : UInt64 :=
  let at_ : UInt64 := (3 * i) >>> 1
  let two : UInt64 := picked m at_ * 256 + picked m (at_ + 1)
  if i &&& 1 = 0 then (4096 : UInt64) * i + two >>> 4 else (4096 : UInt64) * i + (two &&& 4095)

/-- The tree of the lowest layer. -/
def lowest (m : @& Mem w) : UInt64 :=
  (picked m 21 &&& 63) <<< 48 + picked m 22 <<< 40 + picked m 23 <<< 32 + picked m 24 <<< 24 +
    picked m 25 <<< 16 + picked m 26 <<< 8 + picked m 27

/-- The leaf in a layer. -/
def leaf (m : @& Mem w) (layer : UInt64) : UInt64 :=
  if layer = 0 then (picked m 28 &&& 1) * 256 + picked m 29
  else lowest m >>> (9 * (layer - 1)) &&& 511

/-- The key of the 14 trees. -/
def forest (t : @& Input n) (m : Mem w) : Mem w :=
  let tree := lowest m
  let pair := leaf m 0
  let m := loop 14 0 m fun i m =>
    let index := choice m i
    let m := take t m (1 + 13 * i)
    let m := once m 0 tree 3 pair 0 index
    let m := climb t m 12 (2 + 13 * i) 0 tree 3 pair index
    .again (i + 1) (remember m i)
  gather m 28 0 tree 4 pair

/-- What the next layer signs is what is worked on. -/
@[inline] def pass (m : Mem w) : Mem w :=
  let m := put m 21 (word m 23)
  put m 22 (word m 24)

/-- The root of the tree of one layer. -/
def layerRoot (t : @& Input n) (m : Mem w) (layer : UInt64) : Mem w :=
  let tree := lowest m >>> (9 * layer)
  let pair := leaf m layer
  let first := 183 + 44 * layer
  let m := loop 35 0 (sum m) fun i m =>
    let number := digit m i
    let m := chain (take t m (first + i)) layer tree pair i number
    .again (i + 1) (remember m i)
  let m := gather m 70 layer tree 1 pair
  climb t m 9 (first + 35) layer tree 2 0 pair

/-! ## The whole -/

/-- Puts away the key, and what is the same for each hash of a tree. -/
def prepare (m : Mem w) : Mem w :=
  let m := put m 21 (word m 0)
  let m := put m 22 (word m 1)
  let m := put m 29 (word m 2)
  let m := put m 30 (word m 3)
  let m := startCall w m
  let m := feed m (word m 21)
  let m := feed m (word m 22)
  let m := loop 6 0 m fun i m => .again (i + 1) (feed m 0)
  let m := put m 17 (word m 0)
  let m := put m 18 (word m 1)
  let m := put m 19 (word m 2)
  put m 20 (word m 3)

/-- Starts a hash with the first part of the signature and the seed. -/
def opening (t : @& Input n) (m : Mem w) : Mem w :=
  let m := startCall w m
  let m := feed (feed m (long t 0)) (long t 8)
  let m := feed m (word m 21)
  feed m (word m 22)

/-- Ends a hash, and takes all of it. -/
def closeAll (m : Mem w) : Mem w :=
  let m := finish m
  let m := put m 25 (word m 0)
  let m := put m 26 (word m 1)
  let m := put m 27 (word m 2)
  put m 28 (word m 3)

/-- Works out what the message chooses. -/
def choose (t : @& Input n) (m : Mem w) : Mem w :=
  let m := opening t m
  let m := feed m (word m 29)
  let m := feed m (word m 30)
  let m := closeAll (loop (n - 7856) 7856 m fun i m => .again (i + 1) (byte m (t.at i)))
  let m := opening t m
  let m := feed m (word m 25)
  let m := feed m (word m 26)
  let m := feed m (word m 27)
  let m := feed m (word m 28)
  closeAll (four m 0)

/-- The root that the signature leads to. -/
def climbAll (t : @& Input n) (m : Mem w) : Mem w :=
  loop 7 0 (pass (forest t m)) fun j m => .again (j + 1) (pass (layerRoot t m j))

/-- Verifies. The answer is word 0. -/
def verify (t : @& Input n) (m : Mem w) : Mem w :=
  if 7856 ≤ n ∧ 128 ≤ w then
    let m := climbAll t (choose t (prepare m))
    if word m 21 = word m 29 ∧ word m 22 = word m 30 then put m 0 1 else put m 0 0
  else put m 0 0

/-- Says whether the signature at the start of `n` bytes is right for the bytes after it and for the key in words 0
to 3. -/
@[export lean_boot_signature_verify]
def verifyCall (n w : UInt64) (t : Input n) (m : Mem w) : Mem w := Mem.after t (verify t m)

end LeanBoot.Core.SlhDsa

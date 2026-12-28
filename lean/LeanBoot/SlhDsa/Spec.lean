-- SPDX-License-Identifier: MIT
import LeanSha256.Hash.Spec

/-!
# Signatures: what the core must answer

How FIPS 205 verifies a signature, for the parameter set SLH-DSA-SHA2-128s. Section, table and algorithm numbers are
that document's. A key has 32 bytes: the public seed, and the root of the highest tree. A signature has 7,856 bytes, which are
491 parts of 16.

Table 2 gives the parameters. There are seven layers of trees of height 9, and 14 trees of height 12 sign the message.
A tree of a layer signs with chains of 15 steps, 32 for the digits of what is signed and 3 for their sum.

The standard changes one address step by step. Here each hash has its address written out.
-/

namespace LeanBoot.Spec.SlhDsa

open LeanSha256.Spec (digest)

/-! ## Numbers and bytes (section 4.4) -/

/-- The lowest `k` bytes of a number, the highest first: `toByte`. -/
def number (n k : Nat) : List UInt8 := (List.range k).map fun i => UInt8.ofNat (n / 256 ^ (k - 1 - i))

/-- The number that bytes stand for, the highest first: `toInt`. -/
def toInt (bytes : List UInt8) : Nat := bytes.foldl (fun n b => 256 * n + b.toNat) 0

/-- Part `i` of a signature: `n` bytes from `n i` on, with `n = 16`. -/
def part (bytes : List UInt8) (i : Nat) : List UInt8 := (bytes.drop (16 * i)).take 16

/-! ## Hashes (sections 4.2 and 11.2) -/

/-- What a hash is for, and where. -/
structure Address where
  /-- The layer of the tree, from the lowest. -/
  layer : Nat
  /-- The tree in its layer. -/
  tree : Nat
  /-- The type. -/
  kind : Nat
  /-- The key pair, for the types that have one. -/
  pair : Nat
  /-- The chain, or the height in a tree. -/
  second : Nat
  /-- The step of a chain, or the place at a height. -/
  third : Nat

/-- An address in 22 bytes, as section 11.2 shortens it for SHA-256. -/
def Address.bytes (x : Address) : List UInt8 :=
  number x.layer 1 ++ number x.tree 8 ++ number x.kind 1 ++ number x.pair 4 ++ number x.second 4 ++
    number x.third 4

/-- The functions `F`, `H` and `Tₗ` (section 11.2.1). -/
def short (seed : List UInt8) (x : Address) (data : List UInt8) : List UInt8 :=
  (digest (seed ++ List.replicate 48 0 ++ (x.bytes ++ data))).bytes.take 16

/-- What a message chooses with the first part of a signature: the function `H_msg` (section 11.2.1). Its 30 bytes are the first ones
here, since one block of `MGF1` is enough. -/
def chosen (start key message : List UInt8) : List UInt8 :=
  (digest (start ++ key.take 16 ++ (digest (start ++ key ++ message)).bytes ++ List.replicate 4 0)).bytes

/-! ## Chains (section 5) -/

/-- Goes `steps` steps along a chain, from step `first` (algorithm 5). -/
def chain (seed : List UInt8) (x : Address) (first : Nat) (value : List UInt8) : (steps : Nat) → List UInt8
  | 0 => value
  | k + 1 => short seed { x with third := first + k } (chain seed x first value k)

/-- Digit `i` of the 32 that a node has, of 4 bits each. -/
def nibble (node : List UInt8) (i : Nat) : Nat := toInt node / 16 ^ (31 - i) % 16

/-- How many steps the first `n` digits leave. -/
def left (node : List UInt8) : (n : Nat) → Nat
  | 0 => 0
  | n + 1 => left node n + (15 - nibble node n)

/-- Digit `i` of the 35 that are signed (algorithm 8, lines 1 to 7). -/
def digit (node : List UInt8) (i : Nat) : Nat :=
  if i < 32 then nibble node i else left node 32 / 16 ^ (34 - i) % 16

/-- The key that a signature of `node` by chains gives (algorithm 8). `ends i` is where chain `i` of the signature
begins. -/
def chains (seed : List UInt8) (layer tree leaf : Nat) (ends : Nat → List UInt8) (node : List UInt8) : List UInt8 :=
  short seed ⟨layer, tree, 1, leaf, 0, 0⟩ ((List.range 35).flatMap fun i =>
    chain seed ⟨layer, tree, 0, leaf, i, 0⟩ (digit node i) (ends i) (15 - digit node i))

/-! ## Trees (sections 6, 7 and 8) -/

/-- The node at a height above leaf `index`, from the leaf and the neighbours on the way (algorithm 11, lines 8 to 18, and
algorithm 17, lines 8 to 17). -/
def climb (seed : List UInt8) (x : Address) (index : Nat) (neighbour : Nat → List UInt8) (leaf : List UInt8) :
    (height : Nat) → List UInt8
  | 0 => leaf
  | k + 1 =>
    let node := climb seed x index neighbour leaf k
    short seed { x with second := k + 1, third := index / 2 ^ (k + 1) }
      (if index / 2 ^ k % 2 = 0 then node ++ neighbour k else neighbour k ++ node)

/-- The leaf that the message chooses in tree `i` of the 14, counted through all of them (algorithm 17, line 4). -/
def choice (choices : List UInt8) (i : Nat) : Nat :=
  4096 * i + toInt (choices.take 21) / 4096 ^ (13 - i) % 4096

/-- The tree of the lowest layer that the message chooses (algorithm 20, line 13). -/
def lowest (choices : List UInt8) : Nat := toInt ((choices.drop 21).take 7) % 2 ^ 54

/-- The tree on the way up in a layer (algorithm 13, line 9). -/
def tree (choices : List UInt8) (layer : Nat) : Nat := lowest choices / 2 ^ (9 * layer)

/-- The leaf on the way up in a layer (algorithm 20, line 14, and algorithm 13, line 8). -/
def leaf (choices : List UInt8) : (layer : Nat) → Nat
  | 0 => toInt ((choices.drop 28).take 2) % 512
  | j + 1 => tree choices j % 512

/-- The root of tree `i` of the 14 that sign the message. -/
def rootOf (seed choices signature : List UInt8) (i : Nat) : List UInt8 :=
  let x : Address := ⟨0, lowest choices, 3, leaf choices 0, 0, choice choices i⟩
  climb seed x (choice choices i) (fun k => part signature (1 + 13 * i + 1 + k))
    (short seed x (part signature (1 + 13 * i))) 12

/-- The key of the 14 trees (algorithm 17). -/
def forest (seed choices signature : List UInt8) : List UInt8 :=
  short seed ⟨0, lowest choices, 4, leaf choices 0, 0, 0⟩
    ((List.range 14).flatMap (rootOf seed choices signature))

/-- The root of the tree of one layer, which signs `node` (algorithm 11). -/
def layerRoot (seed choices signature : List UInt8) (j : Nat) (node : List UInt8) : List UInt8 :=
  climb seed ⟨j, tree choices j, 2, 0, 0, 0⟩ (leaf choices j) (fun k => part signature (183 + 44 * j + 35 + k))
    (chains seed j (tree choices j) (leaf choices j) (fun i => part signature (183 + 44 * j + i)) node) 9

/-- What the first `n` layers make of the key of the 14 trees (algorithm 13). -/
def top (seed choices signature : List UInt8) : (n : Nat) → List UInt8
  | 0 => forest seed choices signature
  | j + 1 => layerRoot seed choices signature j (top seed choices signature j)

/-- Whether a signature of a message is right: `slh_verify_internal` (algorithm 20). For a message that is signed as it is, with
a context, the standard puts a zero, the length of the context and the context before it (algorithm 24). -/
def verify (key signature message : List UInt8) : Bool :=
  signature.length = 7856 ∧
    top (key.take 16) (chosen (part signature 0) key message) signature 7 = key.drop 16

end LeanBoot.Spec.SlhDsa

-- SPDX-License-Identifier: MIT

/-!
# What devices say: what the core must answer

Small decisions on numbers that a virtio device states about itself, and on the bytes that a
terminal sends. Each is a function of a few numbers, with no memory and no loop.

**Kinds of device** are their numbers in Virtio 1.2, section 5: 2 is a disk, 3 a console and 4
a source of entropy.

**Keys.** A terminal sends a key that has no character as a few bytes that start with `ESC`, in
the way of xterm and ECMA-48: `ESC [`, numbers and signs, and a letter or `~`; or `ESC O` and a
letter. Modifiers, the numbers after the first, are left out. Keys that are not
known are dropped whole, so their bytes never look like something that was typed.
-/

namespace LeanBoot.Spec.Devices

/-! ## Finding a device -/

/-- The kind of device behind some registers, by its number, the magic value and the version, or
0 if the firmware has no use for it. -/
def kind (id magic version : Nat) : Nat :=
  if magic = 0x74726976 ∧ version = 2 ∧ 2 ≤ id ∧ id ≤ 4 then id else 0

/-- The features the firmware knows for a kind of device. Version 1 and `ACCESS_PLATFORM` are
bits 32 and 33. For a disk, `SIZE_MAX`, `RO`, `BLK_SIZE` and `FLUSH` are bits 1, 5, 6 and 9. -/
def known (kind : Nat) : Nat := 3 * 2 ^ 32 + if kind = 2 then 2 + 32 + 64 + 512 else 0

/-- The features to take, or 0 if the device does not follow Virtio 1. -/
def features (kind offered : Nat) : Nat :=
  if offered.testBit 32 = true then offered &&& known kind else 0

/-! ## Disks -/

/-- The size of the blocks: 512 bytes if the disk does not say, or 0 if it says anything else
than 512 or 4,096. -/
def blockSize (features stated : Nat) : Nat :=
  if features.testBit 6 = false then 512
  else if stated = 512 ∨ stated = 4096 then stated else 0

/-- How many blocks there are. A disk of 2^55 sectors or more is not used, so an offset in
bytes always fits a word. -/
def blocks (size sectors : Nat) : Nat :=
  if sectors < 2 ^ 55 ∧ size ≠ 0 then sectors / (size / 512) else 0

/-- The most bytes for one request. -/
def largest (size features room most : Nat) : Nat :=
  let room := if features.testBit 1 = true ∧ most < room then most else room
  if size = 0 then 0 else room / size * size

/-- Whether a transfer is refused: 0 if not, 1 if it is not of whole blocks, and 2 if some of
them are not on the disk. -/
def refusal (blocks size first length : Nat) : Nat :=
  if size = 0 ∨ length % size ≠ 0 then 1
  else if first + length / size ≤ blocks then 0 else 2

/-- The sector where a transfer goes on. -/
def sector (size first done : Nat) : Nat := (first * (size / 512) + done / 512) % 2 ^ 64

/-- The bytes of the next request. -/
def piece (largest left : Nat) : Nat := min largest left

/-- Whether a request did all it was asked for. -/
def whole (writable length status : Nat) : Nat := if length = writable ∧ status = 0 then 1 else 0

/-! ## Memory for a device -/

/-- Whether some bytes are inside a range. -/
def inside (at_ size start length : Nat) : Nat :=
  if start ≤ at_ ∧ at_ + size ≤ start + length then 1 else 0

/-- The first page boundary from an address on, or 0 if there is none. -/
def pageFrom (at_ : Nat) : Nat := if at_ ≤ 2 ^ 64 - 4096 then (at_ + 4095) / 4096 * 4096 else 0

/-- Where to look on: here, if some bytes do not touch a range, and otherwise in the first page
after the range. -/
def beside (at_ size start length : Nat) : Nat :=
  if at_ + size ≤ start ∨ start + length ≤ at_ then at_ else pageFrom (start + length)

/-- Whether a pool is one for the disk with the variables: whole frames of 64 KiB, and two of them at least.
The operating system maps the pool for the firmware, and its pages may be as large as a frame. -/
def framed (start length : Nat) : Nat :=
  if start % 65536 = 0 ∧ length % 65536 = 0 ∧ 131072 ≤ length then 1 else 0

/-! ## Keys -/

/-- How far the bytes of a key have come. -/
inductive State where
  /-- No key has begun. -/
  | ground
  /-- After `ESC`. -/
  | escape
  /-- After `ESC [`. -/
  | bracket
  /-- After `ESC O`. -/
  | letter
  /-- In the first number after `ESC [`. -/
  | number (n : Nat)
  /-- After it, in what does not matter: `;`, later numbers and other signs. -/
  | rest (n : Nat)
  deriving DecidableEq, Repr

/-- The largest number that is kept. A larger one is taken for it. -/
def limit : Nat := 99

/-- A state as a number. -/
def State.code : State → Nat
  | ground => 0
  | escape => 1
  | bracket => 2
  | letter => 3
  | number n => 16 + n
  | rest n => 128 + n

/-- The state of a number. One that names no state is that of no key. -/
def State.of (code : Nat) : State :=
  if code = 1 then escape else if code = 2 then bracket else if code = 3 then letter
  else if 16 ≤ code ∧ code ≤ 16 + limit then number (code - 16)
  else if 128 ≤ code ∧ code ≤ 128 + limit then rest (code - 128)
  else ground

/-- An `EFI_INPUT_KEY`: a scan code, or a character. Both are 0 if there is no key. -/
structure Key where
  /-- The scan code. -/
  scan : Nat
  /-- The character. -/
  char : Nat
  deriving DecidableEq, Repr

/-- No key. -/
def Key.none : Key := ⟨0, 0⟩

/-- The scan code of a key that ends in a letter: arrows, Home, End, and F1 to F4. -/
def scanOfLetter (byte : Nat) : Nat :=
  if 65 ≤ byte ∧ byte ≤ 68 then byte - 64
  else if byte = 72 then 5 else if byte = 70 then 6
  else if 80 ≤ byte ∧ byte ≤ 83 then byte - 69
  else 0

/-- The scan code of a key that is a number and `~`: Home, Insert, Delete, End, Page Up, Page
Down, and F1 to F12. -/
def scanOfNumber (n : Nat) : Nat :=
  if n = 1 ∨ n = 7 then 5 else if n = 2 then 7 else if n = 3 then 8
  else if n = 4 ∨ n = 8 then 6 else if n = 5 then 9 else if n = 6 then 10
  else if 11 ≤ n ∧ n ≤ 15 then n else if 17 ≤ n ∧ n ≤ 21 then n - 1
  else if n = 23 ∨ n = 24 then n - 2
  else 0

/-- What a byte means that belongs to no such key. Delete is what a terminal's backspace key
sends. Zero, and bytes that are not ASCII, are dropped. -/
def plain (byte : Nat) : State × Key :=
  if byte = 27 then (.escape, .none)
  else if byte = 127 then (.ground, ⟨0, 8⟩)
  else if byte < 128 then (.ground, ⟨0, byte⟩)
  else (.ground, .none)

/-- What the last byte of a key means, or one that no key has there. -/
def last (byte scan : Nat) : State × Key :=
  if byte < 32 ∨ 126 < byte then plain byte else (.ground, ⟨scan, 0⟩)

/-- Takes one byte: the next state, and the key that is complete with it, if there is one. -/
def key (state : State) (byte : Nat) : State × Key :=
  let digit := 48 ≤ byte ∧ byte ≤ 57
  let inner := 32 ≤ byte ∧ byte ≤ 63
  match state with
  | .ground => plain byte
  -- `ESC` twice is the key once, and perhaps the start of another.
  | .escape =>
    if byte = 91 then (.bracket, .none) else if byte = 79 then (.letter, .none)
    else if byte = 27 then (.escape, ⟨0x17, 0⟩) else plain byte
  | .letter => last byte (scanOfLetter byte)
  | .bracket =>
    if digit then (.number (byte - 48), .none)
    else if inner then (.rest 0, .none)
    else last byte (scanOfLetter byte)
  | .number n =>
    if digit then (.number (min limit (10 * n + (byte - 48))), .none)
    else if inner then (.rest n, .none)
    else last byte (if byte = 126 then scanOfNumber n else scanOfLetter byte)
  | .rest n =>
    if inner then (.rest n, .none)
    else last byte (if byte = 126 then scanOfNumber n else scanOfLetter byte)

/-- What it means that no more bytes came: `ESC` alone is a key, and an unfinished one is
dropped. -/
def quiet (state : State) : Key := if state = .escape then ⟨0x17, 0⟩ else .none

/-- A state and a key as one number. -/
def pack (state : State) (key : Key) : Nat := state.code + 65536 * key.char + 4294967296 * key.scan

/-! ## All of it -/

/-- One question. The numbers are any at all. -/
inductive Ask where
  /-- See `kind`. -/
  | kind (id magic version : UInt64)
  /-- See `features`. -/
  | features (kind offered : UInt64)
  /-- See `blockSize`. -/
  | blockSize (features stated : UInt64)
  /-- See `blocks`. -/
  | blocks (size sectors : UInt64)
  /-- See `largest`. -/
  | largest (size features room most : UInt64)
  /-- See `refusal`. -/
  | refusal (blocks size first length : UInt64)
  /-- See `sector`. -/
  | sector (size first done : UInt64)
  /-- See `piece`. -/
  | piece (largest left : UInt64)
  /-- See `whole`. -/
  | whole (writable length status : UInt64)
  /-- See `inside`. -/
  | inside (at_ size start length : UInt64)
  /-- See `pageFrom`. -/
  | pageFrom (at_ : UInt64)
  /-- See `beside`. -/
  | beside (at_ size start length : UInt64)
  /-- See `key`. -/
  | key (state byte : UInt64)
  /-- See `quiet`. -/
  | quiet (state : UInt64)
  /-- See `framed`. -/
  | framed (start length : UInt64)

/-- The answer. -/
def Ask.answer : Ask → Nat
  | .kind a b c => Devices.kind a.toNat b.toNat c.toNat
  | .features a b => Devices.features a.toNat b.toNat
  | .blockSize a b => Devices.blockSize a.toNat b.toNat
  | .blocks a b => Devices.blocks a.toNat b.toNat
  | .largest a b c d => Devices.largest a.toNat b.toNat c.toNat d.toNat
  | .refusal a b c d => Devices.refusal a.toNat b.toNat c.toNat d.toNat
  | .sector a b c => Devices.sector a.toNat b.toNat c.toNat
  | .piece a b => Devices.piece a.toNat b.toNat
  | .whole a b c => Devices.whole a.toNat b.toNat c.toNat
  | .inside a b c d => Devices.inside a.toNat b.toNat c.toNat d.toNat
  | .pageFrom a => Devices.pageFrom a.toNat
  | .beside a b c d => Devices.beside a.toNat b.toNat c.toNat d.toNat
  | .key a b => let next := Devices.key (.of a.toNat) b.toNat; pack next.1 next.2
  | .quiet a => pack .ground (Devices.quiet (.of a.toNat))
  | .framed a b => Devices.framed a.toNat b.toNat

end LeanBoot.Spec.Devices

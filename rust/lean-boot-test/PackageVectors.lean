-- SPDX-License-Identifier: MIT
import LeanBoot.Spec.Hii

/-!
Prints packages and lists of them, made from a fixed seed, with questions about them and the
specification's answers, as decimal numbers. Each comes whole, cut short, and with bytes changed.
`src/packages.rs` reads them.
-/

open LeanBoot
open LeanBoot.Spec.Hii (Question)

/-- The next number of a fixed sequence. -/
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- Random numbers. -/
abbrev Make := StateT UInt64 IO

/-- A number below `bound`. -/
def below (bound : Nat) : Make Nat := do
  modify next
  return ((← get) >>> 33).toNat % bound

/-- Prints numbers. -/
def print (values : List Nat) : Make Unit := IO.println (" ".intercalate (values.map toString))

/-- An array as the specification takes it. -/
def given_ (bytes : Array UInt8) : Bytes := ⟨bytes.size, fun i => bytes[i]?.getD 0⟩

/-- A number as so many bytes. -/
def little (value : Nat) : (count : Nat) → Array UInt8
  | 0 => #[]
  | count + 1 => #[value.toUInt8] ++ little (value / 256) count

/-- A text with its 0. -/
def text (wide : Bool) : Make (Array UInt8) := do
  let mut bytes := #[]
  for _ in [0:← below 5] do bytes := bytes ++ little (65 + (← below 400) % (if wide then 400 else 60)) (if wide then 2 else 1)
  return bytes ++ little 0 (if wide then 2 else 1)

/-- A block of strings of any kind. A number stands for a lower one, most of the time. -/
def block : Make (Array UInt8) := do
  let wide := (← below 2) = 1
  let letters := if wide then 0x14 else 0x10
  match ← below 11 with
  | 0 | 1 => return #[letters] ++ (← text wide)
  | 2 => return #[letters + 1, (← below 4).toUInt8] ++ (← text wide)
  | 3 | 4 =>
    let count ← below 4
    let mut bytes := #[letters + 2] ++ little count 2
    for _ in [0:count] do bytes := bytes ++ (← text wide)
    return bytes
  | 5 =>
    let count ← below 3
    let mut bytes := #[letters + 3, (← below 4).toUInt8] ++ little count 2
    for _ in [0:count] do bytes := bytes ++ (← text wide)
    return bytes
  | 6 => return #[0x20] ++ little (1 + (← below 5)) 2
  | 7 => return #[0x21] ++ little (← below 6) 2
  | 8 => return #[0x22, (← below 6).toUInt8]
  | 9 =>
    let name ← text true
    let rest ← below 3
    let kind ← below 3
    let head := #[3, 4, 6][kind]!
    return #[(0x30 + kind).toUInt8, 0x40] ++ little (head + 7 + name.size + rest) #[1, 2, 4][kind]! ++
      #[(← below 9).toUInt8] ++ little (← below 60000) 6 ++ name ++ little 0 rest
  | _ => return #[0x30, 0x99, 5, 1, 2]

/-- A package with this kind and content. -/
def package (kind : UInt8) (content : Array UInt8) : Array UInt8 :=
  little (content.size + 4) 3 ++ #[kind] ++ content

/-- A package of strings. -/
def strings (most : Nat) : Make (Array UInt8) := do
  let language := #["en-US", "fr;de", "en;fr;x-a", ""][← below 4]!.toUTF8.data
  let start := little (47 + language.size) 4
  let mut bytes := start ++ start ++ little 0 34 ++ language ++ #[0]
  for _ in [0:← below most] do bytes := bytes ++ (← block)
  return package 4 (bytes ++ #[0])

/-- A package of keyboard layouts. -/
def keyboards : Make (Array UInt8) := do
  let count ← below 4
  let mut bytes := little count 2
  for _ in [0:count] do
    let more ← below 4
    bytes := bytes ++ little (23 + more) 2 ++ little (← below 1000) (21 + more)
  return package 9 bytes

/-- A package with a GUID, of two that there are. -/
def named : Make (Array UInt8) := do
  return package 1 (little (7 + 2 ^ 64 * (← below 2)) 16 ++ little 9 (← below 4))

/-- A package that is one font. -/
def face : Make (Array UInt8) := do return package 7 (little (← below 60000) 22 ++ (← text true))

/-- A list of packages. -/
def list : Make (Array UInt8) := do
  let mut bytes := #[]
  for _ in [0:← below 5] do
    bytes := bytes ++ (← match ← below 5 with
      | 0 | 1 => strings 5
      | 2 => keyboards
      | 3 => named
      | _ => face)
  bytes := bytes ++ package 0xdf #[]
  return little 77 16 ++ little (bytes.size + 20) 4 ++ bytes

/-- What a number stands for, as the Rust side says it. -/
def said (a : Spec.Hii.Named) (number : Nat) : List Nat :=
  let c := a.found
  [a.place, number - a.first, a.first + c.count - 1 - number, c.next] ++
    if c.kind = 2 then [1, c.wide, c.font, c.from_, a.start, a.end_]
    else if c.kind = 3 then [2, c.from_] else [3]

/-- Whether a number leads to a string, or to none, within some steps. It takes very long to go round
in a circle here. The tests of `lean-boot-packages` do that. -/
def ends (b : Bytes) : (steps number : Nat) → Bool
  | 0, _ => false
  | steps + 1, number => match Spec.Hii.named b number with
    | none => true
    | some a => a.found.kind ≠ 3 || ends b steps a.found.from_

/-- Prints a question of some numbers, and its answer. -/
def tell (question : List Nat) (answer : Option (List Nat)) : Make Unit := do
  let padded := fun (l : List Nat) (count : Nat) => (l ++ List.replicate count 0).take count
  print (padded question 5 ++ match answer with
    | none => [0]
    | some l => 1 :: padded l 10)

/-- An answer, as the core gives it. -/
def ask (question : Question) (b : Bytes) : Option (List Nat) := Spec.Hii.ask question b

/-- Prints bytes, and everything that can be asked about them as a package. -/
def aboutPackage (bytes : Array UInt8) : Make Unit := do
  let b := given_ bytes
  print (1 :: bytes.size :: bytes.toList.map (·.toNat))
  tell [4] ((ask .strings b).map fun
    | [languages, language, numbers, place, font] => [languages, language, numbers - 1, place, font]
    | _ => [])
  for number in [0, 1, 2, 3, 4, 5, 6, 8, 11, 14, 65535] do
    tell [5, number] ((Spec.Hii.named b number).map (said · number))
    if ends b 40 number then tell [6, number] (ask (.string number) b)
  let mut place := 0
  for i in [0:4] do
    match ask (.font place) b with
    | some [number, form, end_, after] =>
      tell [7, i] (some [number, form + 6, end_])
      place := after
    | _ =>
      tell [7, i] none
      break
  tell [8] (ask .face b)
  let mut start := 6
  for i in [0:4] do
    match ask (.layout i start) b with
    | some [end_] =>
      tell [9, i] (some [start, end_])
      start := end_
    | _ =>
      tell [9, i] none
      break
  print [0]

/-- The same for a list. -/
def aboutList (bytes : Array UInt8) : Make Unit := do
  let b := given_ bytes
  print (1 :: bytes.size :: bytes.toList.map (·.toNat))
  tell [1] (ask .good b)
  for place in [0, 20, ← below (bytes.size + 9), 2 ^ 32 + 20, 2 ^ 64 - 1] do
    tell [2, place] ((ask (.package place) b).filter (·.head? ≠ some 0xdf))
    for (kind, high) in [(4, 0), (9, 0), (7, 0), (1, 0), (1, 1), (0xdf, 0)] do
      let low := if kind = 1 then 7 else 0
      tell [3, kind, low, high, place] ((ask (.typed kind low high place) b).map fun _ => [])
  print [0]

/-- Gives bytes whole, cut short, and changed. -/
def spoil (bytes : Array UInt8) (about : Array UInt8 → Make Unit) (from_ changes : Nat) : Make Unit := do
  about bytes
  about (bytes.extract 0 (← below bytes.size))
  for _ in [0:changes] do
    let place := from_ + (← below (bytes.size - from_))
    about (bytes.set! place #[0, 1, 2, 4, 0x10, 0x16, 0x20, 0x21, 0x31, 0x40, 0xdf, 0xff][← below 12]!)

def main : IO Unit := do
  let work : Make Unit := do
    for _ in [0:45] do
      let bytes ← strings 9
      -- What the blocks say, and where they start.
      spoil bytes aboutPackage 50 2
      spoil bytes aboutPackage 0 1
    for _ in [0:12] do
      spoil (← keyboards) aboutPackage 0 2
      spoil (← face) aboutPackage 0 1
    for _ in [0:45] do spoil (← list) aboutList 16 3
    print [2]
  discard <| work.run 20261225

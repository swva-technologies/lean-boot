-- SPDX-License-Identifier: MIT

/-!
# What lean-boot promises

Every theorem this project exists to prove, as a statement a reader can check
without reading a proof. `lean/LeanBoot/Promises/Theorems.lean` lists what is proved. Each `structure … : Prop`
is one core's list of promises, and each of its fields is one promise. The step of
`planning/PLAN.md` that builds a core also proves its list, in
`lean/LeanBoot/Promises/Theorems.lean`, where the audit counts it as kept.

**How to read it.** Each section first says, as plain data, what the core is given
and what it answers. A core may not exist yet, so its functions are
parameters. Everything else is defined here in full: what a GPT checksum covers,
what the 64 KiB rule says, which bytes a chain of clusters names.

**Rules for changing it.** A statement changes only in a pull request that says so.
One that turns out false or too strong is reported to the maintainer, never
weakened quietly. `docs/THREAT_MODEL.md` says what these promises are worth
and where they stop.

Numbers here are unbounded, so nothing wraps. A core works on 64-bit words, and
proving that its words mean these numbers is part of `Core.Promise.equal`.

**What three lists leave out.** The device tree reader's, the program loader's and the page
tables' lists say that an answer is safe to act on, not that it is the one that was needed. An
empty answer, or a refusal, would satisfy most of them. Which answer is right is their
specification's to say, and `Core.Promise.equal` ties the running code
to it.
-/

namespace LeanBoot

/-! ## Vocabulary -/

/-- Bytes that someone else may have written: how many there are, and each one. -/
structure Bytes where
  /-- How many bytes there are. -/
  size : Nat
  /-- The byte at each offset. Offsets from `size` on mean nothing. -/
  byte : Nat → UInt8

/-- The bytes at `start`, `start + 1`, …, `length` of them, as a list. -/
def Bytes.slice (b : Bytes) (start length : Nat) : List UInt8 :=
  (List.range length).map fun i => b.byte (start + i)

/-- A little-endian number of `count` bytes at `start`. -/
def Bytes.little (b : Bytes) (start : Nat) : (count : Nat) → Nat
  | 0 => 0
  | count + 1 => (b.byte start).toNat + 256 * b.little (start + 1) count

/-- A big-endian number of `count` bytes at `start`. -/
def Bytes.big (b : Bytes) (start : Nat) : (count : Nat) → Nat
  | 0 => 0
  | count + 1 => 256 * b.big start count + (b.byte (start + count)).toNat

/-- A range: where it starts and how long it is. -/
structure Span where
  /-- Its first position. -/
  start : Nat
  /-- How many positions it has. -/
  length : Nat
  deriving DecidableEq, Repr

/-- The range holds this position. -/
def Span.Holds (s : Span) (p : Nat) : Prop := s.start ≤ p ∧ p < s.start + s.length

/-- The range lies inside the first `size` positions. -/
def Span.Inside (s : Span) (size : Nat) : Prop := s.start + s.length ≤ size

/-- Two ranges share no position. -/
def Span.Apart (a b : Span) : Prop :=
  a.start + a.length ≤ b.start ∨ b.start + b.length ≤ a.start

/-- The states some calls can lead to, from any allowed start, whatever the calls
are and in whatever order they come. -/
inductive Reachable {State Call Reply : Type} (start : State → Prop)
    (step : State → Call → State × Reply) : State → Prop where
  /-- A start is reachable. -/
  | start {s : State} : start s → Reachable start step s
  /-- One more call leads to a reachable state. -/
  | step {s : State} (c : Call) : Reachable start step s → Reachable start step (step s c).1

/-! ## 1. Every core

These hold for each core below, on every input, however it was made.

Two more facts are not fields, because no core that compiles can break them. A
core reaches memory only through a load and a store that take a proof that the
address is inside the memory it was given. And Lean accepts only functions that
stop.
-/

/-- A core beside its specification. -/
structure Core (Config Input Answer : Type) where
  /-- What the core should answer. -/
  specification : Config → Input → Answer
  /-- What the code that is linked answers. -/
  running : Config → Input → Answer
  /-- How many times its loops go round. Every loop of a core is one shared
  function that counts its own rounds, so this is not a separate estimate. -/
  rounds : Config → Input → Nat
  /-- The most rounds allowed. It is given the firmware's fixed limits and the sizes
  of the buffers it handed over. It is not given what is in them, so nothing a disk
  or a device says can raise it. -/
  budget : Config → Nat

/-- What every core promises. -/
structure Core.Promise {Config Input Answer : Type} (core : Core Config Input Answer) : Prop where
  /-- The code that runs answers exactly what the specification says. -/
  equal : ∀ config input, core.running config input = core.specification config input
  /-- One call does a limited amount of work, whatever the input holds. -/
  bounded : ∀ config input, core.rounds config input ≤ core.budget config

/-! ## 2. Device tree reader -/

namespace DeviceTree

/-- The size a flattened tree states for itself: a big-endian number at offset 4. -/
def statedSize (tree : Bytes) : Nat := tree.big 4 4

/-- What the reader hands to the rest of the firmware in one answer. -/
structure Found where
  /-- Names and other text, each without its closing zero. -/
  strings : List Span
  /-- The values of properties. -/
  values : List Span
  /-- Memory and register ranges the tree describes, as addresses. -/
  addresses : List Span

/-- What the device tree reader promises. `find` answers one question about a
tree, or refuses. -/
structure Promise {Question : Type} (find : Question → Bytes → Option Found) : Prop where
  /-- Every string lies inside the tree, by the size it states and by the size the
  reader was given. Its closing zero does too, and there is none before it. -/
  strings_inside : ∀ question tree found, find question tree = some found →
    ∀ s ∈ found.strings,
      s.start + s.length < statedSize tree ∧ statedSize tree ≤ tree.size ∧
        tree.byte (s.start + s.length) = 0 ∧ ∀ p, s.Holds p → tree.byte p ≠ 0
  /-- Every property's value lies inside the tree. -/
  values_inside : ∀ question tree found, find question tree = some found →
    ∀ v ∈ found.values, v.Inside (statedSize tree) ∧ statedSize tree ≤ tree.size
  /-- An address range the tree describes does not run past the end of the
  64-bit address space. -/
  addresses_do_not_wrap : ∀ question tree found, find question tree = some found →
    ∀ a ∈ found.addresses, a.Inside (2 ^ 64)
  /-- A tree larger than the 2 MiB that Linux's boot protocol allows is refused. -/
  large_refused : ∀ question tree, 2 ^ 21 < statedSize tree → find question tree = none

end DeviceTree

/-! ## 3. Memory map -/

namespace MemoryMap

/-- UEFI's memory types that this firmware uses or lets a program ask for. -/
inductive Kind where
  /-- `EfiReservedMemoryType`. -/
  | reserved
  /-- `EfiLoaderCode`. -/
  | loaderCode
  /-- `EfiLoaderData`. -/
  | loaderData
  /-- `EfiBootServicesCode`. -/
  | bootCode
  /-- `EfiBootServicesData`. -/
  | bootData
  /-- `EfiRuntimeServicesCode`. -/
  | runtimeCode
  /-- `EfiRuntimeServicesData`. -/
  | runtimeData
  /-- `EfiConventionalMemory`: free. -/
  | free
  /-- `EfiACPIReclaimMemory`: where the device tree goes. -/
  | acpiReclaim
  /-- `EfiACPIMemoryNVS`. -/
  | acpiNvs
  /-- A number a boot loader or a vendor defined, `0x70000000` and up. -/
  | custom (number : Nat)
  deriving DecidableEq, Repr

/-- The kinds UEFI's 64 KiB rule names (UEFI 2.11, section 2.3.6). -/
def Kind.namedByRule : Kind → Bool
  | .reserved | .runtimeCode | .runtimeData | .acpiNvs => true
  | _ => false

/-- The kinds that stay the firmware's after the operating system starts. -/
def Kind.isRuntime : Kind → Bool
  | .runtimeCode | .runtimeData => true
  | _ => false

/-- One entry of the map. Pages are 4 KiB. -/
structure Entry where
  /-- What the pages are for. -/
  kind : Kind
  /-- The pages, by number. -/
  pages : Span
  /-- Its attributes. -/
  attributes : Nat
  deriving DecidableEq, Repr

/-- The map shows this page as free. -/
def Free (map : List Entry) (page : Nat) : Prop :=
  ∃ e ∈ map, e.kind = .free ∧ e.pages.Holds page

/-- The map shows this page as being of this kind. -/
def Shows (map : List Entry) (kind : Kind) (page : Nat) : Prop :=
  ∃ e ∈ map, e.kind = kind ∧ e.pages.Holds page

/-- UEFI's 64 KiB rule, so that an operating system with 64 KiB pages can map
runtime memory. Where a 64 KiB frame holds a page of a named kind, all the
frame's RAM has the same attributes. We ask more of runtime memory: the whole
frame is of that one kind, so code and data can get different permissions. -/
def FrameRule (map : List Entry) : Prop :=
  ∀ e ∈ map, ∀ e' ∈ map, ∀ p p', e.pages.Holds p → e'.pages.Holds p' → p / 16 = p' / 16 →
    (e.kind.namedByRule = true → e.attributes = e'.attributes) ∧
    (e.kind.isRuntime = true → e.kind = e'.kind)

/-- Where a program wants its pages. -/
inductive Place where
  /-- Anywhere. -/
  | any
  /-- With no byte above this address. -/
  | below (address : Nat)
  /-- At exactly this address. -/
  | exactly (address : Nat)

/-- A call that may change the map. -/
inductive Call where
  /-- `AllocatePages`. -/
  | allocatePages (kind : Kind) (place : Place) (count : Nat)
  /-- `FreePages`. -/
  | freePages (address count : Nat)
  /-- `AllocatePool`. -/
  | allocatePool (kind : Kind) (bytes : Nat)
  /-- `FreePool`. -/
  | freePool (address : Nat)
  /-- `ExitBootServices`, with the caller's map key. -/
  | exit (key : Nat)

/-- The bytes a call asks for, if it asks for any. Asking the pool for none counts as
asking for one, because programs do that and expect an address. -/
def Call.wants : Call → Nat
  | .allocatePages _ _ count => 4096 * count
  | .allocatePool _ bytes => max bytes 1
  | _ => 0

/-- The kind of memory a call asks for, if it asks for any. -/
def Call.kind : Call → Option Kind
  | .allocatePages kind _ _ | .allocatePool kind _ => some kind
  | _ => none

/-- Why a call is refused. -/
inductive Refusal where
  /-- `EFI_INVALID_PARAMETER`. -/
  | invalidParameter
  /-- `EFI_OUT_OF_RESOURCES`. -/
  | outOfResources
  /-- `EFI_NOT_FOUND`. -/
  | notFound
  /-- Boot services have ended. -/
  | ended
  deriving DecidableEq, Repr

/-- What a call answers. -/
inductive Reply where
  /-- It was done. -/
  | done
  /-- Memory at this address was handed out. -/
  | block (address : Nat)
  /-- It was refused. -/
  | refused (why : Refusal)
  deriving DecidableEq, Repr

/-- The memory a guest starts with, in whole pages. -/
structure Memory where
  /-- All its RAM. -/
  ram : List Span
  /-- The part that no program may ever be given: the firmware's own code and data, the
  device tree and what it reserves. -/
  own : List Span

/-- The memory services as a machine. -/
structure Machine where
  /-- Everything it remembers. -/
  State : Type
  /-- How it may start, given the guest's memory. -/
  start : Memory → State → Prop
  /-- One call. -/
  step : State → Call → State × Reply
  /-- What `GetMemoryMap` would show. -/
  map : State → List Entry
  /-- The map key it would give. -/
  key : State → Nat
  /-- Whether boot services have ended. -/
  ended : State → Bool
  /-- Whether a page was handed out by `AllocatePages` and not yet freed. -/
  paged : State → Nat → Prop
  /-- The blocks that `AllocatePool` handed out and that are not yet freed, each with
  its address and the bytes asked for. -/
  blocks : State → List Span
  /-- Whether a page is one that `AllocatePool` cuts its blocks from. -/
  pool : State → Nat → Prop
  /-- The most entries the map can hold, a size the firmware chose. -/
  capacity : Nat

/-- The byte at an address is handed out and not yet freed. -/
def Machine.Live (m : Machine) (s : m.State) (x : Nat) : Prop :=
  m.paged s (x / 4096) ∨ ∃ b ∈ m.blocks s, b.Holds x

/-- What a call does to the memory that is handed out, given its answer. A program can
free some of the pages it was given, but only a whole block. Any other pair of call and
answer hands out nothing and takes nothing back. -/
def Machine.HandsOver (m : Machine) (s s' : m.State) : Call → Reply → Prop
  | .allocatePages _ _ count, .block a => (m.blocks s').Perm (m.blocks s) ∧
      ∀ p, m.paged s' p ↔ m.paged s p ∨ Span.Holds ⟨a / 4096, count⟩ p
  | .allocatePool _ bytes, .block a =>
      (m.blocks s').Perm (⟨a, max bytes 1⟩ :: m.blocks s) ∧ ∀ p, m.paged s' p ↔ m.paged s p
  | .freePages address count, .done => address % 4096 = 0 ∧ 0 < count ∧
      (∀ p, Span.Holds ⟨address / 4096, count⟩ p → m.paged s p) ∧
      (m.blocks s').Perm (m.blocks s) ∧
      ∀ p, m.paged s' p ↔ m.paged s p ∧ ¬ Span.Holds ⟨address / 4096, count⟩ p
  | .freePool address, .done =>
      (∃ size, (m.blocks s).Perm (⟨address, size⟩ :: m.blocks s')) ∧
      ∀ p, m.paged s' p ↔ m.paged s p
  | _, _ => (m.blocks s').Perm (m.blocks s) ∧ ∀ p, m.paged s' p ↔ m.paged s p

/-- What the memory services promise, for any RAM and after any calls. -/
structure Promise (m : Machine) : Prop where
  /-- At the start boot services have not ended, nothing is handed out and the pool has
  no pages. The map shows all RAM as free but the part that is never given out. -/
  starts_empty : ∀ mem s, m.start mem s →
    m.ended s = false ∧ m.blocks s = [] ∧ (∀ p, ¬ m.paged s p ∧ ¬ m.pool s p) ∧
      ∀ p, (∃ r ∈ mem.own, r.Holds p) ↔ (∃ r ∈ mem.ram, r.Holds p) ∧ ¬ Free (m.map s) p
  /-- That part never becomes free, never goes to the pool, and is always shown as the
  same kind. -/
  own_kept : ∀ mem s p, Reachable (m.start mem) m.step s → (∃ r ∈ mem.own, r.Holds p) →
    ¬ Free (m.map s) p ∧ ¬ m.pool s p ∧ ∀ call kind, Shows (m.map s) kind p →
      Shows (m.map (m.step s call).1) kind p
  /-- The map never outgrows the room it has. -/
  fits : ∀ mem s, Reachable (m.start mem) m.step s → (m.map s).length ≤ m.capacity
  /-- No entry is empty, and no two entries overlap. -/
  entries_apart : ∀ mem s, Reachable (m.start mem) m.step s →
    (m.map s).Pairwise (fun a b => a.pages.Apart b.pages) ∧ ∀ e ∈ m.map s, 0 < e.pages.length
  /-- The entries cover exactly the guest's RAM: every page of it and nothing
  else. -/
  covers_ram : ∀ mem s, Reachable (m.start mem) m.step s →
    ∀ p, (∃ e ∈ m.map s, e.pages.Holds p) ↔ ∃ r ∈ mem.ram, r.Holds p
  /-- Memory is never handed out twice. A block handed out is as large as was
  asked and shares no byte with memory that is handed out. It lies in pages the map
  showed as free, or in the pool's own, so it is never the firmware's code or data.
  Address 0 is never handed out, since it reads as "none". -/
  handed_out_once : ∀ mem s call a, Reachable (m.start mem) m.step s →
    (m.step s call).2 = .block a →
      a ≠ 0 ∧ 0 < call.wants ∧
      (∀ x, Span.Holds ⟨a, call.wants⟩ x →
        ¬ m.Live s x ∧ (Free (m.map s) (x / 4096) ∨ m.pool s (x / 4096)))
  /-- What is handed out changes only as `HandsOver` says. So freeing one block never
  frees another, and freeing what was never handed out is refused. -/
  hands_over : ∀ mem s call, Reachable (m.start mem) m.step s →
    m.HandsOver s (m.step s call).1 call (m.step s call).2
  /-- The pool grows only by free pages. -/
  pool_from_free : ∀ mem s call p, Reachable (m.start mem) m.step s →
    m.pool (m.step s call).1 p → m.pool s p ∨ Free (m.map s) p
  /-- The map shows a block's pages as the kind that was asked for, and goes on doing so
  while they are handed out. An operating system reuses memory by its kind. -/
  kind_right : ∀ mem s call, Reachable (m.start mem) m.step s →
    (∀ a kind, (m.step s call).2 = .block a → call.kind = some kind →
      ∀ x, Span.Holds ⟨a, call.wants⟩ x → Shows (m.map (m.step s call).1) kind (x / 4096)) ∧
    ∀ x kind, m.Live s x → m.Live (m.step s call).1 x → Shows (m.map s) kind (x / 4096) →
      Shows (m.map (m.step s call).1) kind (x / 4096)
  /-- Pages are where the program wanted them. -/
  placed : ∀ mem s kind count a limit, Reachable (m.start mem) m.step s →
    ((m.step s (.allocatePages kind (.exactly limit) count)).2 = .block a → a = limit) ∧
    ((m.step s (.allocatePages kind (.below limit) count)).2 = .block a →
      a + 4096 * count ≤ limit + 1)
  /-- A live byte is never in memory the map shows as free. -/
  live_not_free : ∀ mem s, Reachable (m.start mem) m.step s →
    ∀ x, m.Live s x → ¬ Free (m.map s) (x / 4096)
  /-- A block starts on a page if pages were asked for, and on a multiple of 8
  bytes otherwise. -/
  aligned : ∀ mem s call a, Reachable (m.start mem) m.step s → (m.step s call).2 = .block a →
    a % 8 = 0 ∧ ∀ kind place count, call = .allocatePages kind place count → a % 4096 = 0
  /-- `ExitBootServices`, called with any key but the current one is refused, and nothing
  changes. (UEFI lets a program's own notification functions run during the call.
  What they do is theirs; this is about the call itself.) -/
  stale_key : ∀ mem s key, Reachable (m.start mem) m.step s → m.ended s = false →
    key ≠ m.key s → m.step s (.exit key) = (s, .refused .invalidParameter)
  /-- Boot services end when `ExitBootServices` succeeds, and at no other time. -/
  ends_at_exit : ∀ mem s call, Reachable (m.start mem) m.step s →
    (m.ended (m.step s call).1 = true ↔
      m.ended s = true ∨ (m.step s call).2 = .done ∧ ∃ key, call = .exit key)
  /-- From then on every call is refused for that reason, and before then none is. -/
  ended_refuses : ∀ mem s call, Reachable (m.start mem) m.step s →
    (m.ended s = true → m.step s call = (s, .refused .ended)) ∧
    (m.ended s = false → (m.step s call).2 ≠ .refused .ended)
  /-- A key goes stale as soon as the map changes, and never becomes current again:
  keys only grow, and grow whenever the map differs. -/
  keys_grow : ∀ mem s call, Reachable (m.start mem) m.step s →
    m.key s ≤ m.key (m.step s call).1 ∧
      (m.map (m.step s call).1 ≠ m.map s → m.key s < m.key (m.step s call).1)
  /-- A refused call changes nothing at all. -/
  refused_unchanged : ∀ mem s call why, Reachable (m.start mem) m.step s →
    (m.step s call).2 = .refused why → (m.step s call).1 = s
  /-- UEFI's 64 KiB rule holds, in the stronger form of `FrameRule`. -/
  frame_rule : ∀ mem s, Reachable (m.start mem) m.step s → FrameRule (m.map s)
  /-- Loader memory is not refused while it could be given. Before boot services end, if
  enough free pages lie together, off page 0, and the map has room for the two
  entries a split can add, the call succeeds. -/
  gives_what_it_has : ∀ mem s kind first count, Reachable (m.start mem) m.step s →
    m.ended s = false → kind = .loaderCode ∨ kind = .loaderData → 0 < count → 0 < first →
    (∀ p, Span.Holds ⟨first, count⟩ p → Free (m.map s) p) →
    (m.map s).length + 2 ≤ m.capacity → m.key s + 1 < 2 ^ 64 →
    ∃ a, (m.step s (.allocatePages kind .any count)).2 = .block a

end MemoryMap

/-! ## 4. Program loader -/

namespace Loader

/-- One copy from the program's file into its allocation. -/
structure Copy where
  /-- Where the bytes are in the file. -/
  source : Span
  /-- Where they start in the allocation. -/
  target : Nat

/-- What the firmware does to load one program. It carries out exactly this. -/
structure Plan where
  /-- The size of the allocation in 4 KiB pages. -/
  pages : Nat
  /-- The headers and sections to copy. -/
  copies : List Copy
  /-- The 8-byte words to relocate, by offset. -/
  relocations : List Nat
  /-- Where to start the program, by offset. -/
  entry : Nat
  /-- Whether each page can be written while the program runs. -/
  writable : Nat → Bool
  /-- Whether each page can be executed. -/
  executable : Nat → Bool

/-- What the loader promises of any file it accepts. A plan says what every byte of
the allocation holds: what a copy put there, or zero. -/
structure Promise (plan : Bytes → Option Plan) : Prop where
  /-- Every copy reads inside the file and writes inside the allocation. -/
  copies_inside : ∀ file p, plan file = some p → ∀ c ∈ p.copies,
    c.source.Inside file.size ∧ c.target + c.source.length ≤ 4096 * p.pages
  /-- Two copies never write the same byte. -/
  copies_apart : ∀ file p, plan file = some p →
    p.copies.Pairwise fun a b => Span.Apart ⟨a.target, a.source.length⟩ ⟨b.target, b.source.length⟩
  /-- Every relocation changes a whole word inside the allocation. -/
  relocations_inside : ∀ file p, plan file = some p →
    ∀ r ∈ p.relocations, r + 8 ≤ 4096 * p.pages
  /-- No page is ever both writable and executable. Permissions are per page, so a
  file with code and writable data in one page is refused. -/
  never_both : ∀ file p, plan file = some p → ∀ page,
    ¬ (p.writable page = true ∧ p.executable page = true)
  /-- The program starts at an instruction inside an executable page of its own. -/
  entry_executable : ∀ file p, plan file = some p →
    p.entry % 4 = 0 ∧ p.entry < 4096 * p.pages ∧ p.executable (p.entry / 4096) = true

end Loader

/-! ## 5. Virtio queue, driver side -/

namespace Virtqueue

/-- A request the firmware made and has not seen completed. -/
structure Request where
  /-- A number no other request of this queue ever has. -/
  ticket : Nat
  /-- Its buffers, as addresses. -/
  buffers : List Span
  /-- How many bytes of them the device may write. -/
  writable : Nat
  deriving DecidableEq

/-- The numbers a backend put in the queue, each read once into the firmware's own
memory. They can be anything, and can differ from one look to the next. -/
structure Claim where
  /-- The used ring's index. -/
  index : UInt16
  /-- The used entry's descriptor number. -/
  descriptor : UInt32
  /-- How many bytes the device says it wrote. -/
  length : UInt32

/-- The driver's side of one queue, as a machine. -/
structure Machine where
  /-- Everything it remembers, in memory no backend can reach. -/
  State : Type
  /-- How it may start, given the pool the backend can see. -/
  start : Span → State → Prop
  /-- Makes a request; `none` if there is no room or a buffer is not allowed. -/
  submit : State → (buffers : List Span) → (writable : Nat) → State × Option Request
  /-- Looks at what the backend wrote, and accepts at most one completion: the
  request's ticket and the length to use. -/
  receive : State → Claim → State × Option (Nat × Nat)
  /-- The requests made and not completed. -/
  pending : State → List Request
  /-- A number above every ticket given so far. -/
  next : State → Nat

/-- One use of the queue: a request, or a look at anything a backend wrote. -/
def Machine.step (m : Machine) (s : m.State) :
    (List Span × Nat) ⊕ Claim → m.State × (Option Request ⊕ Option (Nat × Nat))
  | .inl (buffers, writable) =>
    ((m.submit s buffers writable).1, .inl (m.submit s buffers writable).2)
  | .inr claim => ((m.receive s claim).1, .inr (m.receive s claim).2)

/-- What the queue promises, whatever a backend writes and whenever. -/
structure Promise (m : Machine) : Prop where
  /-- A queue starts with no request pending. -/
  starts_empty : ∀ pool s, m.start pool s → m.pending s = []
  /-- An accepted completion is for a request the firmware made and has not seen
  completed, with a length no larger than the device was allowed to write. The
  request is then no longer pending, so it is accepted once. -/
  accepts_own_once : ∀ pool s claim ticket length, Reachable (m.start pool) m.step s →
    (m.receive s claim).2 = some (ticket, length) →
      ∃ r ∈ m.pending s, r.ticket = ticket ∧ length ≤ r.writable ∧
        m.pending (m.receive s claim).1 = (m.pending s).erase r
  /-- A claim that is not accepted, or a request that is refused, leaves the pending
  requests as they were. So one that was completed never comes back. -/
  refused_unchanged : ∀ pool s, Reachable (m.start pool) m.step s →
    (∀ claim, (m.receive s claim).2 = none → m.pending (m.receive s claim).1 = m.pending s) ∧
    ∀ buffers writable, (m.submit s buffers writable).2 = none →
      m.pending (m.submit s buffers writable).1 = m.pending s
  /-- A new request is recorded as it was made, with a ticket never given before. The
  device may write no more bytes than the buffers have. -/
  submits : ∀ pool s buffers writable r, Reachable (m.start pool) m.step s →
    (m.submit s buffers writable).2 = some r →
      r.buffers = buffers ∧ r.writable = writable ∧
        writable ≤ (buffers.map (·.length)).sum ∧ m.next s ≤ r.ticket ∧
        r.ticket < m.next (m.submit s buffers writable).1 ∧
        (m.pending (m.submit s buffers writable).1).Perm (r :: m.pending s)
  /-- No two pending requests share a ticket, and the number above every ticket never
  goes down. -/
  tickets_differ : ∀ pool s, Reachable (m.start pool) m.step s →
    ((m.pending s).map (·.ticket)).Nodup ∧ (∀ r ∈ m.pending s, r.ticket < m.next s) ∧
      ∀ use, m.next s ≤ m.next (m.step s use).1
  /-- Every buffer a device is given lies in the pool, so the firmware never points
  a device at the rest of the guest's memory. -/
  buffers_in_pool : ∀ pool s, Reachable (m.start pool) m.step s →
    ∀ r ∈ m.pending s, ∀ b ∈ r.buffers,
      pool.start ≤ b.start ∧ b.start + b.length ≤ pool.start + pool.length

end Virtqueue

/-! ## 6. Partition tables -/

namespace Partition

/-- One step of CRC-32, for one bit. -/
def crcBit (c : UInt32) : UInt32 :=
  if c &&& 1 = 1 then (c >>> 1) ^^^ 0xedb88320 else c >>> 1

/-- CRC-32 as GPT and gzip use it. -/
def crc32 (bytes : List UInt8) : UInt32 :=
  ~~~ bytes.foldl (init := 0xffffffff) fun c b =>
    crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (c ^^^ b.toUInt32))))))))

/-- The size of the disk, which its device states. -/
structure Disk where
  /-- How many blocks it has. -/
  blocks : Nat
  /-- The size of a block in bytes. -/
  blockSize : Nat

/-- One copy of a GPT as it was read: its header block and its entries. -/
structure GptCopy where
  /-- The header's block. -/
  header : Bytes
  /-- The partition entries. -/
  entries : Bytes

/-- The header's bytes, with its own checksum field read as zero. -/
def GptCopy.checksummed (c : GptCopy) : List UInt8 :=
  c.header.slice 0 16 ++ [0, 0, 0, 0] ++ c.header.slice 20 (c.header.little 12 4 - 20)

/-- UEFI 2.11's four checks of a GPT found at block `lba` (section 5.3.2): the
signature `EFI PART`, the header's checksum, the block it says it is in, and the
checksum of the entries. The sizes make the checksums meaningful. -/
structure GptCopy.Valid (disk : Disk) (c : GptCopy) (lba : Nat) : Prop where
  /-- The signature. -/
  signature : c.header.little 0 8 = 0x5452415020494645
  /-- The header fits its block and holds every field that is read. -/
  headerSize : 92 ≤ c.header.little 12 4 ∧ c.header.little 12 4 ≤ disk.blockSize ∧
    c.header.size = disk.blockSize
  /-- The header's checksum. -/
  headerChecksum : (crc32 c.checksummed).toNat = c.header.little 16 4
  /-- It is where it says it is. -/
  position : c.header.little 24 8 = lba
  /-- An entry is at least as large as UEFI says, so it holds every field that is read. -/
  entrySize : 128 ≤ c.header.little 84 4
  /-- All the entries were read. -/
  entriesSize : c.entries.size = c.header.little 80 4 * c.header.little 84 4
  /-- The checksum of the entries. -/
  entriesChecksum : (crc32 (c.entries.slice 0 c.entries.size)).toNat = c.header.little 88 4

/-- The partitions a GPT lists, in its order. An entry is in use if its type, 16 bytes,
is not zero. It names its first block and its last, so one that ends before it starts has
length 0. -/
def GptCopy.partitions (c : GptCopy) : List Span :=
  (List.range (c.header.little 80 4)).filterMap fun i =>
    let entry := i * c.header.little 84 4
    let first := c.entries.little (entry + 32) 8
    if c.entries.little entry 16 = 0 then none
    else some ⟨first, c.entries.little (entry + 40) 8 + 1 - first⟩

/-- The partitions an MBR lists, in its order. An entry is in use if neither its type nor
its length is zero. -/
def mbrPartitions (mbr : Bytes) : List Span :=
  (List.range 4).filterMap fun i =>
    let entry := 446 + 16 * i
    let length := mbr.little (entry + 12) 4
    if mbr.byte (entry + 4) = 0 ∨ length = 0 then none
    else some ⟨mbr.little (entry + 8) 4, length⟩

/-- Which table the partitions came from. -/
inductive Source where
  /-- The GPT in block 1. -/
  | primary
  /-- The GPT in the disk's last block. -/
  | backup
  /-- A classic MBR. -/
  | mbr
  deriving DecidableEq, Repr

/-- An accepted table. -/
structure Table where
  /-- Where it came from. -/
  source : Source
  /-- Its partitions, in blocks. -/
  partitions : List Span

/-- What was read from the disk: block 0 and both copies of the GPT. The backup's
place is the last block, whatever the primary says. -/
structure Reads where
  /-- Block 0. -/
  mbr : Bytes
  /-- What was read as the primary GPT. -/
  primary : GptCopy
  /-- What was read as the backup GPT. -/
  backup : GptCopy

/-- What the table of a given source lists. -/
def Reads.listed (r : Reads) : Source → List Span
  | .primary => r.primary.partitions
  | .backup => r.backup.partitions
  | .mbr => mbrPartitions r.mbr

/-- What the partition reader promises, for any disk. -/
structure Promise (read : Disk → Reads → Option Table) : Prop where
  /-- An accepted table is what the disk lists, with nothing left out or added. So where
  one partition breaks a promise below, the whole table is refused. -/
  listed_right : ∀ disk reads table, read disk reads = some table →
    table.partitions = reads.listed table.source
  /-- Every accepted partition has a block and lies inside the disk. -/
  inside_disk : ∀ disk reads table, read disk reads = some table →
    ∀ p ∈ table.partitions, 0 < p.length ∧ p.Inside disk.blocks
  /-- No two accepted partitions overlap. A table in which two do is refused
  whole. -/
  partitions_apart : ∀ disk reads table, read disk reads = some table →
    table.partitions.Pairwise Span.Apart
  /-- A partition from a GPT lies in the blocks that table calls usable. -/
  inside_usable : ∀ disk reads table, read disk reads = some table →
    ∀ copy, (table.source = .primary ∧ copy = reads.primary) ∨
        (table.source = .backup ∧ copy = reads.backup) →
      ∀ p ∈ table.partitions,
        copy.header.little 40 8 ≤ p.start ∧ p.start + p.length ≤ copy.header.little 48 8 + 1
  /-- The primary GPT is used only if all its checks pass, both checksums
  included. -/
  primary_checked : ∀ disk reads table, read disk reads = some table → table.source = .primary →
    reads.primary.Valid disk 1
  /-- The backup is used only if it passes the same checks in the disk's last block,
  and the primary fails them. A primary that passes is never passed over, not even if
  its partitions are refused. -/
  backup_checked : ∀ disk reads table, read disk reads = some table → table.source = .backup →
    reads.backup.Valid disk (disk.blocks - 1) ∧ ¬ reads.primary.Valid disk 1
  /-- A classic MBR is used only if it has its signature and no entry that marks the
  disk as GPT, so a damaged GPT is never read as an MBR. -/
  mbr_checked : ∀ disk reads table, read disk reads = some table → table.source = .mbr →
    reads.mbr.little 510 2 = 0xaa55 ∧ ∀ i < 4, reads.mbr.byte (450 + 16 * i) ≠ 0xee

end Partition

/-! ## 7. FAT -/

namespace Fat

/-- A FAT volume whose header was accepted. -/
structure Volume where
  /-- The partition's size in sectors. -/
  sectors : Nat
  /-- Bytes in a sector. -/
  sectorSize : Nat
  /-- The sector where cluster 2, the first one, starts. -/
  dataStart : Nat
  /-- The sector where the fixed root directory of FAT12 and FAT16 starts. -/
  rootStart : Nat
  /-- The size of that directory in bytes. FAT32 has none, and this is 0. -/
  rootSize : Nat
  /-- How many data clusters it has; they are numbered from 2. -/
  clusters : Nat
  /-- Bytes in a cluster. -/
  clusterSize : Nat
  /-- What the allocation table holds for each cluster, corrupt or not. -/
  table : Nat → Nat
  /-- Whether a table value marks the end of a chain. -/
  isEnd : Nat → Bool
  /-- Each byte of the partition. -/
  byte : Nat → UInt8

/-- A cluster number that names a data cluster. -/
def Volume.IsData (v : Volume) (c : Nat) : Prop := 2 ≤ c ∧ c < v.clusters + 2

/-- Where a byte of a cluster is in the partition. -/
def Volume.place (v : Volume) (cluster offset : Nat) : Nat :=
  v.dataStart * v.sectorSize + (cluster - 2) * v.clusterSize + offset

/-- The chain from a cluster: each one names the next in the table, and all are data
clusters. -/
inductive Volume.Chain (v : Volume) : Nat → List Nat → Prop where
  /-- A chain of one. -/
  | one {c : Nat} : v.IsData c → v.Chain c [c]
  /-- A cluster, then the chain from the one its table entry names. -/
  | next {c : Nat} {rest : List Nat} :
      v.IsData c → v.Chain (v.table c) rest → v.Chain c (c :: rest)

/-- A file as its directory entry describes it. -/
structure File where
  /-- Its first cluster. -/
  first : Nat
  /-- Its size in bytes, a 32-bit number. -/
  size : Nat

/-- A finished read. -/
structure Read where
  /-- The bytes it returns. -/
  bytes : List UInt8
  /-- Every sector of the partition it asked for, data and table alike. -/
  sectors : List Nat
  /-- How many chain links it followed. -/
  links : Nat

/-- Byte `i` of a read is the partition's byte at `place`, and its sector is among those
the read asked for. -/
def Read.Has (r : Read) (v : Volume) (i place : Nat) : Prop :=
  r.bytes[i]? = some (v.byte place) ∧ (0 < v.sectorSize → place / v.sectorSize ∈ r.sectors)

/-- What reading a file promises, for any table a disk may hold. `none` is a
refusal: the chain ends early or leaves the volume. -/
structure FilePromise (read : Volume → File → (offset length : Nat) → Option Read) : Prop where
  /-- Every chain stops. A walk follows no more links than the part of the file it
  must pass needs, so a chain that runs in a circle stops too. A file is under 4 GiB
  and a cluster at least 512 bytes, so this is under 2 ^ 23 whatever the disk says. -/
  chain_stops : ∀ v f offset length r, 0 < v.clusterSize → read v f offset length = some r →
    r.links ≤ min (offset + length) f.size / v.clusterSize + 1
  /-- Every sector asked for is inside the partition. -/
  sectors_inside : ∀ v f offset length r, read v f offset length = some r →
    ∀ n ∈ r.sectors, n < v.sectors
  /-- A read returns as many bytes as were asked for, or as many as the file has
  left. -/
  length_right : ∀ v f offset length r, read v f offset length = some r →
    r.bytes.length = min length (f.size - offset)
  /-- They are the bytes the file's chain names: byte `i` of the file is byte
  `i % clusterSize` of the chain's cluster number `i / clusterSize`. Reaching each
  cluster after the first takes one link. -/
  bytes_right : ∀ v f offset length r, 0 < v.clusterSize → read v f offset length = some r →
    r.bytes ≠ [] → ∃ chain, v.Chain f.first chain ∧ chain.length ≤ r.links + 1 ∧
      ∀ i < r.bytes.length, ∃ c, chain[(offset + i) / v.clusterSize]? = some c ∧
        r.Has v i (v.place c ((offset + i) % v.clusterSize))

/-- What reading a directory promises. A directory states no size, so its chain is
followed to its end. FAT allows it 65,536 entries of 32 bytes, 2 MiB, and a longer one
is refused. The root directory of FAT12 and FAT16 has no chain, and `root` reads it. -/
structure DirectoryPromise (directory : Volume → (first : Nat) → Option Read)
    (root : Volume → Option Read) : Prop where
  /-- Every chain stops, also one that runs in a circle. -/
  chain_stops : ∀ v first r, 0 < v.clusterSize → directory v first = some r →
    r.links ≤ 2 ^ 21 / v.clusterSize + 1
  /-- A directory that is read is at most 2 MiB. -/
  size_limited : ∀ v first r, directory v first = some r ∨ root v = some r →
    r.bytes.length ≤ 2 ^ 21
  /-- Every sector asked for is inside the partition. -/
  sectors_inside : ∀ v first r, directory v first = some r ∨ root v = some r →
    ∀ n ∈ r.sectors, n < v.sectors
  /-- The bytes are those of the clusters the chain names, each of them whole, up to
  the chain's end mark. One link is followed for each cluster. -/
  bytes_right : ∀ v first r, 0 < v.clusterSize → directory v first = some r →
    ∃ chain, v.Chain first chain ∧ (∃ last, chain.getLast? = some last ∧
      v.isEnd (v.table last) = true) ∧ r.links = chain.length ∧
      r.bytes.length = chain.length * v.clusterSize ∧
      ∀ i < r.bytes.length, ∃ c, chain[i / v.clusterSize]? = some c ∧
        r.Has v i (v.place c (i % v.clusterSize))
  /-- The fixed root directory is read whole, from its own place, and only on a volume
  that has one. -/
  root_right : ∀ v r, root v = some r →
    0 < v.rootSize ∧ r.bytes.length = v.rootSize ∧ r.links = 0 ∧
      ∀ i < r.bytes.length, r.Has v i (v.rootStart * v.sectorSize + i)

end Fat

/-! ## 8. Variables and boot order -/

namespace Variables

/-- What a variable holds. -/
structure Value where
  /-- Its bytes. -/
  data : List UInt8
  /-- Whether the operating system can still read it once boot services end. -/
  runtime : Bool
  /-- Whether it is marked to stay over a restart. -/
  lasts : Bool
  deriving DecidableEq, Repr

/-- A call to the store. -/
inductive Call (Name : Type) where
  /-- Replaces a variable, or removes it if the value has no bytes. -/
  | write (name : Name) (value : Value)
  /-- Adds a value's bytes to the end of a variable, which need not exist yet. -/
  | append (name : Name) (value : Value)
  /-- Boot services end. -/
  | exit

/-- The variable store as a machine. -/
structure Machine (Name : Type) where
  /-- Everything it remembers. -/
  State : Type
  /-- How it may start. -/
  start : State → Prop
  /-- One call, and whether it was accepted. -/
  step : State → Call Name → State × Bool
  /-- What a read of a variable finds. -/
  read : State → Name → Option Value
  /-- What the store holds for a name, also if nobody can read it any more. -/
  holds : State → Name → Option Value
  /-- Whether boot services have ended. -/
  ended : State → Bool
  /-- The most bytes the variables can hold together, which the firmware chose. -/
  capacity : Nat

/-- What the store promises, after any calls. -/
structure Promise {Name : Type} (m : Machine Name) : Prop where
  /-- After an accepted write, a read returns what was written. -/
  reads_last_write : ∀ s name value, Reachable m.start m.step s →
    (m.step s (.write name value)).2 = true →
      m.read (m.step s (.write name value)).1 name =
        if value.data = [] then none else some value
  /-- After an accepted append of one byte or more, a read returns the old bytes and
  then the new. -/
  reads_append : ∀ s name value, Reachable m.start m.step s → value.data ≠ [] →
    (m.step s (.append name value)).2 = true →
      m.read (m.step s (.append name value)).1 name =
        some { value with data := ((m.read s name).map (·.data)).getD [] ++ value.data }
  /-- A call about one variable leaves every other as it was. -/
  others_unchanged : ∀ s name other value, Reachable m.start m.step s → other ≠ name →
    m.read (m.step s (.write name value)).1 other = m.read s other ∧
      m.read (m.step s (.append name value)).1 other = m.read s other
  /-- A refused call changes nothing. -/
  refused_unchanged : ∀ s call, Reachable m.start m.step s →
    (m.step s call).2 = false → (m.step s call).1 = s
  /-- The store never holds more than its size, counted from what can be read: the
  values of any variables, each counted once, fit together. -/
  within_size : ∀ s (names : List Name), Reachable m.start m.step s → names.Nodup →
    (names.map fun name => ((m.read s name).map (·.data.length)).getD 0).sum ≤ m.capacity
  /-- Boot services have not ended at the start, and no write ends them. -/
  ends_at_exit : ∀ s, (m.start s → m.ended s = false) ∧
    ∀ name value, Reachable m.start m.step s →
      m.ended (m.step s (.write name value)).1 = m.ended s ∧
        m.ended (m.step s (.append name value)).1 = m.ended s
  /-- When boot services end, the variables marked for run time stay readable as they
  were and the others are gone. -/
  exit_keeps_runtime : ∀ s name, Reachable m.start m.step s → m.ended s = false →
    m.ended (m.step s .exit).1 = true ∧
      m.read (m.step s .exit).1 name = (m.read s name).filter (·.runtime)
  /-- A read finds what the store holds. Once boot services have ended it finds only what is marked for run
  time. -/
  read_shows : ∀ s name, Reachable m.start m.step s →
    m.read s name = if m.ended s then (m.holds s name).filter (·.runtime) else m.holds s name
  /-- From then on only a variable that is marked both to last and for run time can change, be made or go away.
  Every other one stays as it was, also one that nobody can read any more, and boot services do not end again. -/
  only_lasting_after : ∀ s call, Reachable m.start m.step s → m.ended s = true →
    (∀ name, m.holds (m.step s call).1 name ≠ m.holds s name →
      ∀ value, m.holds s name = some value ∨ m.holds (m.step s call).1 name = some value →
        value.runtime = true ∧ value.lasts = true) ∧
    (m.step s .exit).2 = false

end Variables

namespace BootOrder

/-- What the boot manager works from, read once before it tries anything. -/
structure Settings where
  /-- `BootNext`, if it is set. -/
  next : Option Nat
  /-- `BootOrder`. -/
  order : List Nat
  /-- How many disks could hold the fallback program. -/
  disks : Nat

/-- One thing to try. -/
inductive Attempt where
  /-- The option `Boot####` with this number. -/
  | option (number : Nat)
  /-- `\EFI\BOOT\BOOTAA64.EFI` on this disk. -/
  | fallback (disk : Nat)
  deriving DecidableEq, Repr

/-- How it ended. -/
inductive Ending where
  /-- This attempt started a program that did not return. -/
  | booted (attempt : Attempt)
  /-- Every attempt failed or returned; the firmware says so and stops. -/
  | nothingBoots
  deriving DecidableEq, Repr

/-- Everything there is to try, in UEFI's order: `BootNext`, then `BootOrder`, then
the fallback on each disk. An option that is missing, damaged or not active is an
attempt that fails. -/
def Settings.attempts (s : Settings) : List Attempt :=
  s.next.toList.map .option ++ s.order.map .option ++ (List.range s.disks).map .fallback

/-- What the boot manager promises. `boots` is the world: whether each attempt, by its
position, starts a program that does not return. It can be anything. -/
structure Promise (choose : Settings → (boots : Nat → Bool) → List Attempt × Ending) : Prop where
  /-- Choosing always ends. What is tried is the front part of the list above, in
  order, so the number of attempts is limited before the first one. -/
  ends : ∀ settings boots, (choose settings boots).1 <+: settings.attempts
  /-- If it says a program was started, the last attempt started it, and no earlier
  one did. -/
  booted_right : ∀ settings boots attempt, (choose settings boots).2 = .booted attempt →
    (choose settings boots).1.getLast? = some attempt ∧
      boots ((choose settings boots).1.length - 1) = true ∧
      ∀ i < (choose settings boots).1.length - 1, boots i = false
  /-- It says that nothing boots only after everything was tried and failed. -/
  nothing_right : ∀ settings boots, (choose settings boots).2 = .nothingBoots →
    (choose settings boots).1 = settings.attempts ∧
      ∀ i < settings.attempts.length, boots i = false

end BootOrder

/-! ### Load options

A variable `Boot####` comes from whoever wrote it, and names a program and bytes for it. -/

namespace LoadOption

/-- What reading an option promises. `read` gives the ranges of its first device path and of the bytes
for the program, or refuses to start it. -/
structure Promise (read : Bytes → Option (Span × Span)) : Prop where
  /-- Both lie inside the variable, and apart. -/
  inside : ∀ option path data, read option = some (path, data) →
    path.Inside option.size ∧ data.Inside option.size ∧ path.Apart data
  /-- The path ends with the node that ends every path. -/
  path_ends : ∀ option path data, read option = some (path, data) →
    4 ≤ path.length ∧ option.slice (path.start + path.length - 4) 4 = [0x7f, 0xff, 4, 0]
  /-- An option that is not marked active is not started. -/
  active : ∀ option path data, read option = some (path, data) → option.little 0 4 % 2 = 1

end LoadOption

/-! ## 9. Handles and protocols -/

namespace Handles

/-- A call on the handle table. `Id` is a protocol's GUID, and an interface is the
address the installer gave. -/
inductive Call (Handle Id : Type) where
  /-- Puts a protocol on a new handle. -/
  | create (id : Id) (interface : Nat)
  /-- Puts a protocol on a handle. -/
  | install (handle : Handle) (id : Id) (interface : Nat)
  /-- Takes a protocol off a handle; the last one closes it. -/
  | uninstall (handle : Handle) (id : Id) (interface : Nat)
  /-- Puts a new interface in the place of a protocol's old one. The handle stays open, also
  if this is its only protocol. -/
  | replace (handle : Handle) (id : Id) (old new : Nat)
  /-- Finds a protocol on a handle. -/
  | find (handle : Handle) (id : Id)

/-- The handle a call names, if it names one. -/
def Call.names {Handle Id : Type} : Call Handle Id → Option Handle
  | .create .. => none
  | .install h .. | .uninstall h .. | .replace h .. | .find h _ => some h

/-- What a call answers. -/
inductive Reply (Handle : Type) where
  /-- It was done. -/
  | done
  /-- A handle was made. -/
  | created (handle : Handle)
  /-- The protocol's interface. -/
  | found (interface : Nat)
  /-- `EFI_INVALID_PARAMETER`. -/
  | invalidParameter
  /-- The handle is good, and the call was refused for another reason. -/
  | refused

/-- One row of the table: a protocol on a handle. -/
structure Row (Handle Id : Type) where
  /-- The handle. -/
  handle : Handle
  /-- The protocol. -/
  id : Id
  /-- Its interface. -/
  interface : Nat

/-- The handle table as a machine. -/
structure Machine (Handle Id : Type) where
  /-- Everything it remembers. -/
  State : Type
  /-- How it may start. -/
  start : State → Prop
  /-- One call. -/
  step : State → Call Handle Id → State × Reply Handle
  /-- Every protocol on every handle. -/
  rows : State → List (Row Handle Id)
  /-- The handles that were closed. -/
  closed : State → Handle → Prop
  /-- The most rows, a size the firmware chose. -/
  capacity : Nat

/-- A handle is open while a protocol is on it. -/
def Machine.Open {Handle Id : Type} (m : Machine Handle Id) (s : m.State) (h : Handle) : Prop :=
  ∃ r ∈ m.rows s, r.handle = h

/-- What a call does to the rows, given its answer. Any other pair of call and answer
leaves them as they were. -/
def Changes {Handle Id : Type} (rows rows' : List (Row Handle Id)) :
    Call Handle Id → Reply Handle → Prop
  | .create id interface, .created h => rows'.Perm (⟨h, id, interface⟩ :: rows)
  | .install h id interface, .done => rows'.Perm (⟨h, id, interface⟩ :: rows)
  | .uninstall h id interface, .done => rows.Perm (⟨h, id, interface⟩ :: rows')
  | .replace h id old new, .done => ∃ others,
      rows.Perm (⟨h, id, old⟩ :: others) ∧ rows'.Perm (⟨h, id, new⟩ :: others)
  | _, _ => rows' = rows

/-- What the table promises, after any calls with any arguments. -/
structure Promise {Handle Id : Type} (m : Machine Handle Id) : Prop where
  /-- A call that names a handle that is not open is refused and changes nothing.
  That covers a number that was never a handle, and a closed one. -/
  unknown_refused : ∀ s call h, Reachable m.start m.step s → call.names = some h → ¬ m.Open s h →
    m.step s call = (s, .invalidParameter)
  /-- A call changes the one row it names, and only if it was done. -/
  changes_right : ∀ s call, Reachable m.start m.step s →
    Changes (m.rows s) (m.rows (m.step s call).1) call (m.step s call).2
  /-- A closed handle is never open again, so a program cannot reach a new object
  through an old handle. -/
  closed_for_good : ∀ s call h, Reachable m.start m.step s → m.closed s h →
    ¬ m.Open s h ∧ m.closed (m.step s call).1 h
  /-- A handle whose last protocol goes is closed. -/
  closes : ∀ s call h, Reachable m.start m.step s → m.Open s h → ¬ m.Open (m.step s call).1 h →
    m.closed (m.step s call).1 h
  /-- A new handle was never used before. -/
  created_new : ∀ s call h, Reachable m.start m.step s → (m.step s call).2 = .created h →
    ¬ m.Open s h ∧ ¬ m.closed s h ∧ m.Open (m.step s call).1 h
  /-- The table stays well formed: no handle has the same protocol twice, and the
  rows fit. -/
  well_formed : ∀ s, Reachable m.start m.step s →
    ((m.rows s).map fun r => (r.handle, r.id)).Nodup ∧ (m.rows s).length ≤ m.capacity
  /-- What a search finds is on the handle that was named. -/
  finds_right : ∀ s h id interface, Reachable m.start m.step s →
    (m.step s (.find h id)).2 = .found interface → ⟨h, id, interface⟩ ∈ m.rows s

end Handles

namespace Mapping

/-! What Arm's processor finds for an address in tables in memory (Arm ARM, D8.2 and D8.3), as
the firmware sets it up: granules of 4 KiB, addresses of 39 bits, and memory types 0 for normal
memory and 1 for device registers. -/

/-- `count` bits of a word, from bit `low` on, as a number. -/
def field (d : UInt64) (low count : Nat) : Nat := d.toNat / 2 ^ low % 2 ^ count

/-- What the processor lets the firmware and its programs do with an address. Everything that
is mapped can be read. -/
structure Rights where
  /-- It can be written. -/
  written : Bool
  /-- It can be executed. -/
  executed : Bool
  /-- It is the register of a device, and not memory. -/
  device : Bool
  deriving DecidableEq, Repr

/-- What the processor finds for an address. -/
inductive Walk where
  /-- Any access faults. -/
  | fault
  /-- An access goes to this physical address. -/
  | found (address : Nat) (rights : Rights)
  /-- The tables hold something that this definition does not describe. -/
  | unclear
  deriving DecidableEq, Repr

/-- An entry that maps `size` bytes. Known are those that are shared, used and global, that
only EL1 can access and EL0 cannot execute, and that have no other bit set. -/
def leafEntry (d : UInt64) (size address : Nat) : Walk :=
  if field d 2 3 < 2 ∧ field d 5 2 = 0 ∧ field d 8 4 = 7 ∧ field d 48 5 = 0 ∧ field d 54 10 = 1 ∧
      field d 12 36 * 4096 % size = 0 then
    .found (field d 12 36 * 4096 + address % size)
      ⟨field d 7 1 = 0, field d 53 1 = 0, field d 2 3 = 1⟩
  else .unclear

/-- The walk from the table at `table`. At level 0 an entry maps a page, and each level above
multiplies that by 512. (Arm counts these levels 3, 2 and 1.) -/
def walkFrom (memory : Nat → UInt64) (address : Nat) : (level table : Nat) → Walk
  | 0, table =>
    let d := memory (table + 8 * (address / 4096 % 512))
    if field d 0 2 = 3 then leafEntry d 4096 address else .fault
  | level + 1, table =>
    let size := 4096 * 512 ^ (level + 1)
    let d := memory (table + 8 * (address / size % 512))
    if field d 0 1 = 0 then .fault
    else if field d 1 1 = 0 then leafEntry d size address
    else if field d 2 10 = 0 ∧ field d 48 16 = 0 then
      walkFrom memory address level (field d 12 36 * 4096)
    else .unclear

/-- What the processor finds. `memory` says which word is at each address. -/
def walk (memory : Nat → UInt64) (root address : Nat) : Walk :=
  if address < 2 ^ 39 then walkFrom memory address 2 root else .fault

/-- Where the entries are that a walk from the table at `table` reads. -/
def placesFrom (memory : Nat → UInt64) (address : Nat) : (level table : Nat) → List Nat
  | 0, table => [table + 8 * (address / 4096 % 512)]
  | level + 1, table =>
    let place := table + 8 * (address / (4096 * 512 ^ (level + 1)) % 512)
    if field (memory place) 0 2 = 3 then
      place :: placesFrom memory address level (field (memory place) 12 36 * 4096)
    else [place]

/-- A change that Arm allows with a plain store while the processor uses the entry (D8.16): it
maps nothing before or after, or only its rights change. Any other change needs the old entry
to be taken out first. -/
def Gentle (old new : UInt64) : Prop :=
  old = new ∨ field old 0 1 = 0 ∨ field new 0 1 = 0 ∨
    field old 0 7 = field new 0 7 ∧ field old 8 45 = field new 8 45 ∧
      field old 54 10 = field new 54 10

/-- What the pages of a program may be for. -/
inductive Use where
  /-- Its code: read and executed. -/
  | code
  /-- Its constants: read. -/
  | constants
  /-- Its data: read and written. -/
  | data
  /-- Memory that it asked for to put code in: read, written and executed (decision D8). -/
  | open
  deriving DecidableEq, Repr

/-- What each use allows. -/
def Use.rights : Use → Rights
  | .code => ⟨false, true, false⟩
  | .constants => ⟨false, false, false⟩
  | .data => ⟨true, false, false⟩
  | .open => ⟨true, true, false⟩

/-- Where the firmware's own parts are. What is in none of the three is its data. -/
structure Firmware where
  /-- All of it. -/
  whole : Span
  /-- Its code. -/
  code : Span
  /-- Its constants. -/
  constants : Span
  /-- The page below its stack. -/
  guard : Span

/-- A call. All ranges are of bytes. -/
inductive Call where
  /-- There is RAM here. -/
  | ram (range : Span)
  /-- Nobody may map this memory. -/
  | hide (range : Span)
  /-- That was all the memory. Gives the firmware's parts their rights, if the firmware and the
  device tree, which is here, are in RAM. -/
  | place (tree : Span)
  /-- Maps the registers of a device. The firmware uses the first `least` bytes of them, and
  needs their address to be a multiple of `align`. -/
  | device (registers : Span) (least align : Nat)
  /-- Makes sure that the use of this range can be changed later. -/
  | divide (range : Span)
  /-- Gives pages of a program a use. -/
  | permit (range : Span) (use : Use)

/-- What a call answers. -/
inductive Reply where
  /-- It was done. -/
  | done
  /-- It was refused, because no table is left. -/
  | full
  /-- It was refused for another reason. -/
  | refused
  deriving DecidableEq, Repr

/-- A question about how a range can be used. -/
inductive Need where
  /-- Is it memory? -/
  | read
  /-- Is it memory that can be written? -/
  | write
  /-- Is it memory that can be executed? -/
  | execute
  /-- Is it memory that can be written and not executed? -/
  | data
  /-- Is it memory that can be written and executed? -/
  | open
  /-- Is it registers of devices? -/
  | device
  deriving DecidableEq, Repr

/-- Whether these rights are what is asked for. -/
def Need.met (r : Rights) : Need → Bool
  | .read => !r.device
  | .write => !r.device && r.written
  | .execute => !r.device && r.executed
  | .data => !r.device && r.written && !r.executed
  | .open => !r.device && r.written && r.executed
  | .device => r.device

/-- The page with this address has a byte of the range. -/
def Touches (range : Span) (address : Nat) : Prop := ∃ x, range.Holds x ∧ x / 4096 = address / 4096

/-- The page with this address is all in the range. -/
def Covers (range : Span) (address : Nat) : Prop := ∀ x, x / 4096 = address / 4096 → range.Holds x

/-- The page tables as a machine. -/
structure Machine where
  /-- Everything it remembers, the tables included. -/
  State : Type
  /-- How it may start, given where the firmware is. -/
  start : Firmware → State → Prop
  /-- One call. -/
  step : State → Call → State × Reply
  /-- The word at each address. -/
  memory : State → Nat → UInt64
  /-- The address of the first table. -/
  root : State → Nat
  /-- The word at each address when the core has returned from a call, and Rust has not yet put
  in place the entries that need the old one to be taken out first. -/
  between : State → Call → Nat → UInt64
  /-- Whether all of a range can be used in some way. -/
  usable : State → Span → Need → Bool
  /-- Whether a device's registers may be used, by what is known of the RAM so far. Asked with
  what `Call.device` is given. -/
  apart : State → Span → Nat → Nat → Bool

/-- What the processor finds for an address in this state. -/
def Machine.finds (m : Machine) (s : m.State) (address : Nat) : Walk :=
  walk (m.memory s) (m.root s) address

/-- The states that calls lead to, with every call so far and its answer, the last one first. -/
inductive Machine.After (m : Machine) (fw : Firmware) : List (Call × Reply) → m.State → Prop where
  /-- No call yet. -/
  | start {s : m.State} : m.start fw s → m.After fw [] s
  /-- One more call. -/
  | step {h : List (Call × Reply)} {s : m.State} (c : Call) : m.After fw h s →
      m.After fw ((c, (m.step s c).2) :: h) (m.step s c).1

/-- The use that was last given to an address. -/
def lastUse (address : Nat) : List (Call × Reply) → Option Use
  | (.permit range use, .done) :: h =>
    if range.start ≤ address ∧ address < range.start + range.length then some use
    else lastUse address h
  | _ :: h => lastUse address h
  | [] => none

/-- The pages a call may change have a byte of this range. -/
def Call.target (fw : Firmware) : Call → Span
  | .ram r | .hide r | .device r _ _ | .permit r _ => r
  | .place _ => fw.whole
  | .divide _ => ⟨0, 0⟩

/-- What the page tables promise, wherever the firmware is, after any calls. It is all about
what the processor finds in the words that are in memory. -/
structure Promise (m : Machine) : Prop where
  /-- An address that is mapped is mapped to itself, and no entry is of a kind that `walk`
  does not describe. -/
  same_address : ∀ fw h s, m.After fw h s → ∀ a,
    m.finds s a = .fault ∨ ∃ r, m.finds s a = .found a r
  /-- Nothing can be both written and executed, but for memory that a program asked for to put
  code in, and only until it gets another use. -/
  never_both : ∀ fw h s, m.After fw h s → ∀ a r, m.finds s a = .found a r →
    r.written = true → r.executed = true → lastUse a h = some .open
  /-- What is mapped as memory is in a page that is all RAM. -/
  memory_is_ram : ∀ fw h s, m.After fw h s → ∀ a r, m.finds s a = .found a r →
    r.device = false → ∃ range, (.ram range, .done) ∈ h ∧ Covers range a
  /-- What is mapped as a device's registers was given as such, and its page has no byte of RAM
  and none of the firmware. -/
  devices_apart : ∀ fw h s, m.After fw h s → ∀ a r, m.finds s a = .found a r → r.device = true →
    (∃ range least align, (.device range least align, .done) ∈ h ∧ Touches range a) ∧
      (∀ range, (.ram range, .done) ∈ h → ¬ Touches range a) ∧ ¬ Touches fw.whole a
  /-- Memory that nobody may map is not mapped as memory. -/
  hidden_kept : ∀ fw h s, m.After fw h s → ∀ range, (.hide range, .done) ∈ h →
    ∀ a, Touches range a → ∀ r, m.finds s a = .found a r → r.device = true
  /-- Once it is placed, the firmware has the rights its parts need, whatever is called later:
  no code of it can be written, and no data of it can be executed. -/
  firmware_kept : ∀ fw h s, m.After fw h s → ∀ tree, (.place tree, .done) ∈ h →
    ∀ a, fw.whole.Holds a →
      (fw.guard.Holds a → m.finds s a = .fault) ∧
      (fw.code.Holds a → m.finds s a = .found a Use.code.rights) ∧
      (fw.constants.Holds a → m.finds s a = .found a Use.constants.rights) ∧
      (¬ fw.guard.Holds a → ¬ fw.code.Holds a → ¬ fw.constants.Holds a →
        m.finds s a = .found a Use.data.rights)
  /-- When the firmware is placed, all of the device tree can be read, and it is not in the
  firmware. -/
  tree_readable : ∀ fw h s tree, m.After fw h s → (m.step s (.place tree)).2 = .done →
    ∀ a, tree.Holds a → m.finds (m.step s (.place tree)).1 a = .found a Use.data.rights ∧
      ¬ fw.whole.Holds a
  /-- A call that is done does what it says. -/
  does_right : ∀ fw h s c, m.After fw h s → (m.step s c).2 = .done → ∀ a, match c with
    | .permit range use => range.Holds a → m.finds (m.step s c).1 a = .found a use.rights
    | .device range least align => least ≤ range.length ∧ range.start % align = 0 ∧
        (range.Holds a → m.finds (m.step s c).1 a = .found a ⟨true, false, true⟩)
    | .ram range => Covers range a → m.finds (m.step s c).1 a = .found a Use.data.rights
    | _ => True
  /-- A call changes nothing outside the pages it is about. -/
  others_unchanged : ∀ fw h s c, m.After fw h s → ∀ a, ¬ Touches (c.target fw) a →
    m.finds (m.step s c).1 a = m.finds s a
  /-- A refused call changes nothing that the processor finds. -/
  refused_unchanged : ∀ fw h s c, m.After fw h s → (m.step s c).2 ≠ .done → ∀ a,
    m.finds (m.step s c).1 a = m.finds s a
  /-- Once a range was divided, there is always a table left to change its use. -/
  divided_fits : ∀ fw h s range use, m.After fw h s → (.divide range, .done) ∈ h →
    (m.step s (.permit range use)).2 ≠ .full
  /-- A range can be used as asked if that is what the processor finds for every byte of it. -/
  usable_right : ∀ fw h s range need, m.After fw h s → range.Inside (2 ^ 64) →
    (m.usable s range need = true ↔
      ∀ a, range.Holds a → ∃ r, m.finds s a = .found a r ∧ need.met r = true)
  /-- Registers may be used only if they are apart from the firmware and from all RAM described so
  far, mapped or not. (A range that does not fit in 64 bits cannot be described.) -/
  apart_right : ∀ fw h s range least align, m.After fw h s → m.apart s range least align = true →
    least ≤ range.length ∧ range.start % align = 0 ∧ ∀ a, Touches range a →
      ¬ Touches fw.whole a ∧ ∀ ram reply, (.ram ram, reply) ∈ h → ram.length < 2 ^ 64 →
        ram.Inside (2 ^ 64) → ¬ Touches ram a
  /-- The core itself changes an entry that the processor may hold only where a plain store is
  enough. It leaves every other change to Rust, which takes the old entry out first. -/
  stores_gentle : ∀ fw h s c, m.After fw h s → ∀ a < 2 ^ 39,
    ∀ place ∈ placesFrom (m.memory s) a 2 (m.root s),
      Gentle (m.memory s place) (m.between s c place)

end Mapping

/-! ## 11. What devices say of themselves -/

namespace Devices

/-- The small decisions on numbers that a device, or the device tree, has put there. Each
answers with one word. -/
structure Rules where
  /-- The features to take of a device of this kind that offers these, or 0 to leave it alone. -/
  features : (kind offered : UInt64) → UInt64
  /-- The size of a disk's blocks, by the features taken and the size it states, or 0. -/
  blockSize : (features stated : UInt64) → UInt64
  /-- How many blocks of this size a disk of so many 512-byte sectors has. -/
  blocks : (size sectors : UInt64) → UInt64
  /-- The most bytes for one request: there is room for `room`, and the disk states a `most`. 0
  if no block fits. -/
  largest : (size features room most : UInt64) → UInt64
  /-- Whether `length` bytes from block `first` on can be read or written: 0 if they can. -/
  refusal : (blocks size first length : UInt64) → UInt64
  /-- The 512-byte sector where a transfer goes on after `done` bytes. -/
  sector : (size first done : UInt64) → UInt64
  /-- The bytes of the next request, when so many are left. -/
  piece : (largest left : UInt64) → UInt64
  /-- Whether a completed request did all it was asked for: 1 if so. -/
  whole : (writable length status : UInt64) → UInt64
  /-- Whether `size` bytes at `at_` are inside a range: 1 if so. -/
  inside : (at_ size start length : UInt64) → UInt64
  /-- Where to look on, if `size` bytes at `at_` may not touch a range: at `at_` itself if they
  do not. -/
  beside : (at_ size start length : UInt64) → UInt64

/-- `VIRTIO_F_VERSION_1`: the device follows Virtio 1. -/
def version1 : Nat := 32

/-- Features that would change what the queue core relies on: `INDIRECT_DESC`, `EVENT_IDX`,
`RING_PACKED` and `NOTIFICATION_DATA`. -/
def unwanted : List Nat := [28, 29, 34, 38]

/-- What these decisions promise, whatever the numbers are. -/
structure Promise (r : Rules) : Prop where
  /-- The firmware takes only features that are offered, always version 1, and never one that
  changes how a queue works. -/
  features_right : ∀ kind offered, r.features kind offered ≠ 0 →
    (∀ b, (r.features kind offered).toNat.testBit b = true → offered.toNat.testBit b = true) ∧
      (r.features kind offered).toNat.testBit version1 = true ∧
      ∀ b ∈ unwanted, (r.features kind offered).toNat.testBit b = false
  /-- A disk that is used has blocks of 512 or 4,096 bytes, and all of them are on the disk. -/
  blocks_right : ∀ features stated sectors, r.blockSize features stated ≠ 0 →
    ((r.blockSize features stated).toNat = 512 ∨ (r.blockSize features stated).toNat = 4096) ∧
      (r.blocks (r.blockSize features stated) sectors).toNat *
        (r.blockSize features stated).toNat ≤ 512 * sectors.toNat
  /-- A transfer that is not refused is of whole blocks of the disk. -/
  transfer_on_disk : ∀ blocks size first length, r.refusal blocks size first length = 0 →
    length.toNat % size.toNat = 0 ∧ first.toNat + length.toNat / size.toNat ≤ blocks.toNat
  /-- A transfer goes on in whole blocks, each at its place, and comes to an end. No request is
  larger than there is room for, or than the disk allows if it says so. -/
  requests_right : ∀ features stated sectors room most first length done,
    let size := r.blockSize features stated
    let largest := r.largest size features room most
    let bytes := r.piece largest (length - done)
    size ≠ 0 → largest ≠ 0 → r.refusal (r.blocks size sectors) size first length = 0 →
    done.toNat < length.toNat → done.toNat % size.toNat = 0 →
      0 < bytes.toNat ∧ bytes.toNat % size.toNat = 0 ∧ bytes ≤ room ∧
        done.toNat + bytes.toNat ≤ length.toNat ∧
        (features.toNat.testBit 1 = true → bytes ≤ most) ∧
        512 * (r.sector size first done).toNat = first.toNat * size.toNat + done.toNat ∧
        512 * (r.sector size first done).toNat + bytes.toNat ≤ 512 * sectors.toNat
  /-- What a device has put in a buffer is used only if it says that it wrote all of it and that
  nothing went wrong. -/
  whole_right : ∀ writable length status, r.whole writable length status = 1 →
    length = writable ∧ status = 0
  /-- Memory for a device lies in its pool. -/
  inside_right : ∀ at_ size start length, r.inside at_ size start length = 1 →
    start.toNat ≤ at_.toNat ∧ at_.toNat + size.toNat ≤ start.toNat + length.toNat
  /-- It is taken only where it touches nothing that it must not. -/
  beside_right : ∀ at_ size start length, r.beside at_ size start length = at_ → at_ ≠ 0 →
    Span.Apart ⟨at_.toNat, size.toNat⟩ ⟨start.toNat, length.toNat⟩

end Devices

/-! ## 12. Packages for the HII database

A program gives the database lists of packages. Two kinds are read further, strings and keyboard
layouts. A package of either kind is read by itself, so places in it count from its start. -/

namespace Hii

/-- Some of the bytes, by themselves. -/
def part (b : Bytes) (s : Span) : Bytes := ⟨s.length, fun i => b.byte (s.start + i)⟩

/-- A text from `start` up to `end_`: units of `wide` bytes, and only the last one is 0. -/
def Ends (b : Bytes) (wide start end_ : Nat) : Prop :=
  (wide = 1 ∨ wide = 2) ∧ end_ ≤ b.size ∧ ∃ k, end_ = start + wide * (k + 1) ∧
    b.little (start + wide * k) wide = 0 ∧ ∀ i < k, b.little (start + wide * i) wide ≠ 0

/-- A package of strings as a whole. -/
structure Strings where
  /-- Where its languages end. They start at 46, and have a 0 at the end that is not one of them. -/
  languages : Nat
  /-- Where the first of them ends. -/
  language : Nat
  /-- The number after its highest one. -/
  numbers : Nat
  /-- Where its blocks end. -/
  place : Nat
  /-- The highest number of a font. -/
  font : Nat

/-- What a number of a package stands for. -/
structure Block where
  /-- Where its block starts. -/
  place : Nat
  /-- The first number of the block. -/
  first : Nat
  /-- What the block is: 2 for texts, 3 for the same as another number, 4 for none. -/
  kind : Nat
  /-- The number of a font, or 0. -/
  font : Nat
  /-- The other number, if it is the same as that. -/
  from_ : Nat
  /-- How many numbers the block has. -/
  count : Nat
  /-- Where the next block starts. -/
  next : Nat
  /-- How many bytes a unit of a text has. -/
  wide : Nat
  /-- Where the text of the number starts, if it has one. -/
  start : Nat
  /-- Where that ends, with its 0. -/
  end_ : Nat

/-- A string of a package. -/
structure Text where
  /-- How many bytes a unit has. -/
  wide : Nat
  /-- The number of a font, or 0. -/
  font : Nat
  /-- Where it starts. -/
  start : Nat
  /-- Where it ends, with its 0. -/
  end_ : Nat

/-- A font of a package of strings. -/
structure Font where
  /-- Its number. -/
  number : Nat
  /-- Where its size and its style are, 6 bytes. Its name comes after them. -/
  form : Nat
  /-- Where its name ends, with its 0. -/
  end_ : Nat
  /-- Where to look for the next font. -/
  next : Nat

/-- What can be asked about a list, or about one package. -/
structure Reader where
  /-- Whether to take a list. -/
  good : (list : Bytes) → Bool
  /-- The kind of the package at a place, and where the next one starts. -/
  package : (list : Bytes) → (place : Nat) → Option (Nat × Nat)
  /-- The first package of a type from a place on. A GUID, as two numbers, is a part of the type 1. -/
  typed : (list : Bytes) → (kind low high place : Nat) → Option Nat
  /-- Reads all of a package of strings. -/
  strings : (package : Bytes) → Option Strings
  /-- What a number stands for. -/
  named : (package : Bytes) → (number : Nat) → Option Block
  /-- The string of a number. -/
  string : (package : Bytes) → (number : Nat) → Option Text
  /-- The first font from a place on, or the first of all from 0 on. -/
  font : (package : Bytes) → (place : Nat) → Option Font
  /-- Where the name ends in a package that is one font. It starts at 26. -/
  face : (package : Bytes) → Option Nat
  /-- Where keyboard layout `i` ends, if it starts at a place. -/
  layout : (package : Bytes) → (i place : Nat) → Option Nat

/-- Whether so many keyboard layouts can be read, one after the other. -/
def Layouts (layout : (i place : Nat) → Option Nat) : (count i place : Nat) → Prop
  | 0, _, _ => True
  | count + 1, i, place => ∃ next, layout i place = some next ∧ Layouts layout count (i + 1) next

/-- Packages follow one another from a place on. The last one, and only that, is of the kind `df`, and
the list ends with it. All strings and all keyboard layouts among them can be read. -/
inductive Tiled (r : Reader) (list : Bytes) : (place : Nat) → Prop where
  /-- The last one. -/
  | last {place : Nat} : r.package list place = some (0xdf, list.size) → Tiled r list place
  /-- One with more after it. -/
  | more {place kind next : Nat} : r.package list place = some (kind, next) → kind ≠ 0xdf → kind ≠ 0 →
      (kind = 4 → (r.strings (part list ⟨place, next - place⟩)).isSome = true) →
      (kind = 9 → Layouts (r.layout (part list ⟨place, next - place⟩)) (list.little (place + 4) 2) 0 6) →
      Tiled r list next → Tiled r list place

/-- What reading lists and packages promises. -/
structure Promise (r : Reader) : Prop where
  /-- A package lies inside the list, with its header, and its GUID if it has one. -/
  package_inside : ∀ list place kind next, r.package list place = some (kind, next) →
    kind = (list.byte (place + 3)).toNat ∧ place + 4 ≤ next ∧ next ≤ list.size ∧
      (kind = 1 → place + 20 ≤ next)
  /-- A list that is taken has the length that it states, and packages that fill it. -/
  good_right : ∀ list, r.good list = true → list.little 16 4 = list.size ∧ Tiled r list 20
  /-- A package that is found has the type that was asked for, and is not the end of the list. -/
  typed_right : ∀ list kind low high place found, r.typed list kind low high place = some found →
    place ≤ found ∧ kind ≠ 0xdf ∧ (∃ next, r.package list found = some (kind, next)) ∧
      (kind = 1 → list.little (found + 4) 8 = low ∧ list.little (found + 12) 8 = high)
  /-- The languages of a package lie inside it. All end with a 0, and the first with a 0 or a
  semicolon. The blocks end with a 0 too. -/
  strings_right : ∀ package all, r.strings package = some all →
    46 ≤ all.language ∧ all.language ≤ all.languages ∧ all.languages < package.size ∧
      package.byte all.languages = 0 ∧
      (package.byte all.language = 0 ∨ package.byte all.language = 0x3b) ∧
      (∀ i, 46 ≤ i → i < all.languages → package.byte i ≠ 0) ∧
      (∀ i, 46 ≤ i → i < all.language → package.byte i ≠ 0x3b) ∧
      all.place < package.size ∧ package.byte all.place = 0 ∧
      1 ≤ all.numbers ∧ all.numbers ≤ 0x10000 ∧ all.font < 256
  /-- The numbers of a package are those from 1 up to its highest one. -/
  numbers_right : ∀ package all, r.strings package = some all →
    ∀ number, (r.named package number).isSome = true ↔ 1 ≤ number ∧ number < all.numbers
  /-- A number is one of its block, and the block lies inside. -/
  named_right : ∀ package number b, r.named package number = some b →
    b.first ≤ number ∧ number < b.first + b.count ∧ b.first + b.count ≤ 0x10000 ∧
      b.place < b.next ∧ b.next ≤ package.size ∧ b.font < 256 ∧
      (b.kind = 2 → b.place < b.start ∧ b.end_ ≤ b.next ∧ Ends package b.wide b.start b.end_)
  /-- A string lies inside, and has a 0 at its end and none before. -/
  string_right : ∀ package number text, r.string package number = some text →
    Ends package text.wide text.start text.end_ ∧ text.font < 256
  /-- It is the text that its number stands for, or the string of the number that this one is the same
  as, however long the way to it is. -/
  string_same : ∀ package number b, r.named package number = some b → r.string package number =
    if b.kind = 2 then some ⟨b.wide, b.font, b.start, b.end_⟩
    else if b.kind = 3 then r.string package b.from_ else none
  /-- A number without a block has no string. -/
  string_none : ∀ package number, r.named package number = none → r.string package number = none
  /-- A font lies inside, with its name. The place for the next one is further on, so that whoever
  asks for one after the other comes to an end. -/
  font_right : ∀ package place font, r.font package place = some font →
    font.number < 256 ∧ 0 < font.form ∧ Ends package 2 (font.form + 6) font.end_ ∧
      font.end_ ≤ font.next ∧ place < font.next ∧ font.next ≤ package.size
  /-- So does the name of the font that a package is. -/
  face_right : ∀ package end_, r.face package = some end_ → Ends package 2 26 end_
  /-- A keyboard layout lies inside, with its length, its GUID and 5 bytes more. -/
  layout_inside : ∀ package i place next, r.layout package i place = some next →
    place + 23 ≤ next ∧ next ≤ package.size

end Hii

/-! ## 13. Secure Boot

What is hashed of a program, and which hashes are allowed. What cannot be promised is that nobody finds
two messages with one SHA-256 hash. So the promises are about the message that is hashed. -/

namespace SecureBoot

/-- What is made of a program's file before it is loaded. -/
structure Checked where
  /-- The message whose SHA-256 is the program's hash. -/
  message : List UInt8
  /-- What the loader gets in place of the file. -/
  kept : Bytes

/-- The three places in a file that Authenticode does not hash, because signing changes them: the checksum,
the entry that says where the signatures are, and the signatures. This is whether a byte is in one of the
first two. The header of the program starts where the number at 0x3c says, and only a header with more than 4
entries has the entry. -/
def Unhashed (file : Bytes) (i : Nat) : Prop :=
  let header := file.little 0x3c 4
  Span.Holds ⟨header + 88, 4⟩ i ∨ (4 < file.little (header + 132) 4 ∧ Span.Holds ⟨header + 168, 8⟩ i)

/-- Whether a list has a hash. The list is in UEFI's format for SHA-256 hashes: 28 bytes of header, and 48 for each
hash, the last 32 of them its own. -/
def Listed (list : Bytes) (hash : List UInt8) : Prop :=
  list.little 0 8 = 0x4092504cc1c41626 ∧ list.little 8 8 = 0x28439336f941a9ac ∧
    list.little 16 4 = list.size ∧ list.little 20 4 = 0 ∧ list.little 24 4 = 48 ∧
    ∃ count, list.size = 28 + 48 * count ∧ ∃ i < count, hash = list.slice (28 + 48 * i + 16) 32

/-- What the checks before loading promise. `check` prepares a file or refuses it, and `allows` says whether
a list has a hash. -/
structure Promise (check : Bytes → Option Checked) (allows : (list : Bytes) → (hash : List UInt8) → Bool) :
    Prop where
  /-- Two files with the same message are the same file to the loader. So whatever the loader does with one, it
  does with the other, and no byte that is left out of the hash can matter. -/
  same_program : ∀ file file' a b, check file = some a → check file' = some b →
    a.message = b.message → a.kept = b.kept
  /-- The loader gets the file up to the signatures. Bytes that are not hashed are zeros there. -/
  kept_right : ∀ file a, check file = some a → a.kept.size ≤ file.size ∧ ∀ i < a.kept.size,
    (Unhashed file i → a.kept.byte i = 0) ∧ (¬ Unhashed file i → a.kept.byte i = file.byte i)
  /-- What is cut off is what the entry names as the signatures, up to the end of the file. -/
  cut_right : ∀ file a, check file = some a → a.kept.size < file.size →
    let entry := file.little 0x3c 4 + 168
    file.little entry 4 = a.kept.size ∧ a.kept.size + file.little (entry + 4) 4 = file.size
  /-- The message is every byte that the loader gets, in order, but those two places. -/
  message_right : ∀ file a, check file = some a → ∃ places : List Nat,
    a.message = places.map file.byte ∧ places.Pairwise (· < ·) ∧
      ∀ i, i ∈ places ↔ i < a.kept.size ∧ ¬ Unhashed file i
  /-- A hash is allowed exactly if the list has it. -/
  allows_right : ∀ list hash, allows list hash = true ↔ Listed list hash

/-! A file on a disk can hold more hashes. It begins with a signature of 7,856 bytes, and the rest is the message
that is signed: 16 bytes that say what it is, a number of 8 bytes, and a list. Whether a signature is right is
for `verify` to say, by FIPS 205. That nobody signs without the private key is an assumption, not a promise. -/

/-- Whether a file is one that counts, for the public key and the lowest number that the image states. -/
structure Counts (verify : (key signature message : List UInt8) → Bool) (key : List UInt8) (lowest : UInt64)
    (file : Bytes) : Prop where
  /-- It has room for what stands before the list, and at most 16 KiB. -/
  size : 7880 ≤ file.size ∧ file.size ≤ 16384
  /-- The signature is right for every byte that follows it. -/
  signed : verify key (file.slice 0 7856) (file.slice 7856 (file.size - 7856)) = true
  /-- The message begins with two zeros and the letters `lean-boot list`. -/
  mark : file.little 7856 8 = 0x622d6e61656c0000 ∧ file.little 7864 8 = 0x7473696c20746f6f
  /-- Its number is not too low. -/
  number : lowest.toNat ≤ file.little 7872 8

/-- The list in a file. -/
def rest (file : Bytes) : Bytes := ⟨file.size - 7880, fun i => file.byte (7880 + i)⟩

/-- What the decision about a program promises. `allows` says whether a program with this hash may start, from the list
in the image, the key and the lowest number there, and the file, if there is one. -/
structure DecisionPromise (verify : (key signature message : List UInt8) → Bool)
    (allows : (image : Bytes) → (key : List UInt8) → (lowest : UInt64) → (file : Option Bytes) →
      (hash : List UInt8) → Bool) : Prop where
  /-- It may start exactly if the image's list has its hash, or a file that counts has it. -/
  allows_right : ∀ image key lowest file hash, key.length = 32 → (allows image key lowest file hash = true ↔
    Listed image hash ∨ ∃ f, file = some f ∧ Counts verify key lowest f ∧ Listed (rest f) hash)
  /-- Every byte that is used is signed: two files that count and have the same message allow the same. -/
  signed_right : ∀ image key lowest f f' hash, key.length = 32 → Counts verify key lowest f →
    Counts verify key lowest f' → f.slice 7856 (f.size - 7856) = f'.slice 7856 (f'.size - 7856) →
      allows image key lowest (some f) hash = allows image key lowest (some f') hash

end SecureBoot

/-! ## 14. Variables that last

A small disk of its own keeps the variables over a restart. It has two places for a copy of them, and the firmware
always writes the one that it did not read. So a power cut while it writes costs the change, and not the variables.
Whether a copy is whole is told by a checksum. That finds damage, but it is no protection against someone who writes the disk
on purpose, so nothing about security may depend on what is there. -/

namespace SavedVariables

/-- What the start of a disk says. -/
inductive Kind where
  /-- It holds variables. -/
  | ours
  /-- There are zeros only. -/
  | blank
  /-- There is something else. -/
  | foreign
  deriving DecidableEq, Repr

/-- The words from the start of one of the two places. The firmware looks only at so many as it has room for. -/
abbrev Copy := Nat → UInt64

/-- The two places. -/
structure Disk where
  /-- What is in the first. -/
  first : Copy
  /-- What is in the second. -/
  second : Copy

/-- What is in one of them. -/
def Disk.copy (d : Disk) (second : Bool) : Copy := if second then d.second else d.first

/-- The disk with something else in one of them. -/
def Disk.put (d : Disk) (second : Bool) (copy : Copy) : Disk :=
  if second then { d with second := copy } else { d with first := copy }

/-- A place starts with these words. -/
def Starts (copy : Copy) (words : List UInt64) : Prop := ∀ i, (h : i < words.length) → copy i = words[i]

/-- What a variable holds, with UEFI's attributes. -/
structure Value where
  /-- The attributes. -/
  attributes : UInt64
  /-- Its bytes. -/
  data : List UInt8
  deriving DecidableEq, Repr

/-- A call to the store. -/
inductive Call (Name : Type) where
  /-- Replaces a variable, or removes it if the value has no bytes. -/
  | write (name : Name) (value : Value)
  /-- Adds bytes to the end of a variable. -/
  | append (name : Name) (value : Value)
  /-- Boot services end. -/
  | exit

/-- The store with its disk. -/
structure Machine (Name : Type) where
  /-- Everything the store remembers. -/
  Store : Type
  /-- How it may start. -/
  start : Store → Prop
  /-- One call, and whether it was accepted. -/
  step : Store → Call Name → Store × Bool
  /-- What a variable holds, whether or not the operating system can see it. -/
  read : Store → Name → Option Value
  /-- Whether a variable is one that is kept over a restart. -/
  lasts : Name → Value → Bool
  /-- What the start of a disk says. -/
  kind : Bytes → Kind
  /-- Whether a copy is taken for a whole one. -/
  good : Copy → Bool
  /-- What the firmware remembers of the disk. -/
  Place : Type
  /-- What the firmware makes of a disk when it starts. -/
  load : Disk → Store × Place
  /-- What it writes to save a store: whether that goes to the second place, the words, and what it remembers then. -/
  save : Place → Store → Bool × List UInt64 × Place
  /-- The most words of a copy, which the firmware chose. -/
  most : Nat

/-- What the variables that last promise. In each promise the disk is any at all. -/
structure Promise {Name : Type} (m : Machine Name) : Prop where
  /-- Once a store is saved, a restart finds every variable that lasts as it was, and no other. The firmware then
  remembers what it would remember without the restart, so this and `cut_keeps` hold for every later save too. What
  is behind the words of the copy does not matter. -/
  saved_loads : ∀ d s copy, Reachable m.start m.step s →
    Starts copy (m.save (m.load d).2 s).2.1 →
      let after := m.load (d.put (m.save (m.load d).2 s).1 copy)
      after.2 = (m.save (m.load d).2 s).2.2 ∧
        ∀ name, m.read after.1 name = (m.read s name).filter (m.lasts name)
  /-- If a save is cut off, and what it leaves in its place is not taken for a whole copy, a restart finds
  exactly what it would have found before the save. -/
  cut_keeps : ∀ d s copy, m.good copy = false →
    m.load (d.put (m.save (m.load d).2 s).1 copy) = m.load d
  /-- Whatever the disk holds, the store is one that calls can lead to. So it keeps its own promises. -/
  loads_usable : ∀ d, Reachable m.start m.step (m.load d).1
  /-- Whatever the disk holds, it brings in only variables that last. -/
  loads_lasting : ∀ d name value, m.read (m.load d).1 name = some value → m.lasts name value = true
  /-- A copy has a largest size. -/
  copy_fits : ∀ p s, Reachable m.start m.step s → (m.save p s).2.1.length ≤ m.most
  /-- A disk is taken for a blank one exactly if there are zeros only. -/
  blank_right : ∀ b, m.kind b = .blank ↔ ∀ i < b.size, b.byte i = 0
  /-- A disk is taken for one of variables exactly if it starts with the letters `lean-boot values` and the number 1. -/
  ours_right : ∀ b, m.kind b = .ours ↔ 24 ≤ b.size ∧ b.little 0 8 = 0x6f6f622d6e61656c ∧
    b.little 8 8 = 0x7365756c61762074 ∧ b.little 16 8 = 1

end SavedVariables

end LeanBoot

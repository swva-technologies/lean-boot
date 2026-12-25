<!-- SPDX-License-Identifier: MIT -->
# Decisions

"Maintainer" marks what the maintainer decided in the brief of 24 December 2026.
"Default" marks a technical choice made while planning; the maintainer can change any of
them by saying so. Numbers are never reused.

| ID | Decision | By |
|----|----------|----|
| D1 | The firmware runs in the guest at EL1, never in Odo's monitor | Maintainer |
| D2 | Cores are written in Lean 4.28.0, compiled to C and linked into Rust, without Lean's runtime | Maintainer |
| D3 | No third-party code. Cada and Lean-gz may be used, each pinned to one commit and named in the dependency gate. None is used yet | Maintainer |
| D4 | MIT license. The repository was created with the text of GPL-3.0, which this replaces | Maintainer |
| D5 | UEFI 2.11 reduced to EBBR 2.4.0, with two known gaps: optical images, and the network protocol. So EBBR's conformance profile is not claimed | Maintainer; the last point is a default |
| D6 | One script, `scripts/check.sh`, is everything CI runs | Default |
| D7 | Every loop of a core goes through one shared function that counts its rounds | Default |
| D8 | Memory a program allocates as code may be writable and executable; no other memory may | Maintainer |
| D9 | A partition table with one bad or overlapping partition is refused whole | Default |
| D10 | A wrong map key stops `ExitBootServices` before any notification function runs | Default |
| D11 | Variables live in a 64 KiB store until step 8 measures what shim and GRUB need | Default |
| D12 | With nothing to boot, the firmware says so and powers the guest off | Default |
| D13 | Block writes from a program are passed on. The firmware itself writes nothing to a disk | Default |
| D14 | The device tree reader makes one pass and answers with a list of findings. No range of a property's value leaves it | Default |
| D15 | `llvm-nm` and `llvm-objcopy`, from the pinned Rust toolchain, are allowed tools | Default |
| D16 | Page tables use the largest entries that fit, with a 4 KiB granule | Default |
| D17 | A fault of the firmware is reported on the debug console and powers the guest off | Default |
| D18 | The memory map is one sorted table of 1,024 runs of pages, which is also what `GetMemoryMap` shows | Default |
| D19 | Each block of the pool has whole pages of its own | Default |
| D20 | Memory is given out from the highest address down. The kinds that the 64 KiB rule names come in whole frames of 64 KiB, and are freed only as they were asked for | Default |
| D21 | A device tree whose ranges of RAM overlap is refused | Default |
| D22 | A handle is a number that is given out once. One table of 512 protocols holds all handles | Default |
| D23 | `Handles.Promise` gained the call that puts a new interface in the place of an old one | Default |
| D24 | The loader refuses a file whole if any page would be writable and executable, or if it has more than 96 sections. The headers are loaded as constants | Default |
| D25 | There is no regular tick. The timer interrupts when something is due | Default |
| D26 | Functions of events run at `TPL_CALLBACK` or `TPL_NOTIFY`, and at no other level | Default |
| D27 | Every pointer of a program goes through one module, which asks the page tables | Default |
| D28 | After `ExitBootServices`, the boot services return `EFI_UNSUPPORTED` | Default |
| D29 | Machines without a GICv2 and the virtual timer are refused | Default |
| D30 | What is mapped, and with which rights, is decided by a proved core, before step 5 | Maintainer |
| D31 | That core writes the page tables itself. Only the entry that names a new table is stored by its caller | Default |
| D32 | A device whose pages hold any byte of RAM, or of the firmware, is refused. At most 256 ranges of RAM are taken | Default |

## D2 — How a core is linked

The method is Cada's D11 and Odo's D2. A core's state is 64-bit words the caller owns. A
load and a store of one line each connect Lean to memory, and both take a proof that the
address is inside. The build links each core by itself, which fails if it needs anything
else, and an audit reads the form Lean turns into C and refuses any allocation or
reference count.

## D7 — How "a limited amount of work" is stated

Lean proves that a function stops, not how long it takes. Cada bounds the steps of its
specifications and still owes a bound on the running code. Here every loop of a core is
one function, `LeanBoot.Core.loop`, given a largest number of rounds and the step to repeat,
which the compiler builds into it. Each round adds 1 to a count that is part of the core's
memory in the Lean model and costs no instruction in the compiled code. So the count covers
loops inside loops, and the promise `Core.Promise.bounded` is about it. An audit refuses a
core that recurses in any other way, so no loop escapes the count.

## D8 — Memory that a program allocates

Decided by the maintainer on 24 December 2026: choice A.

The brief says that a section is never both writable and executable. That covers programs
the firmware loads. It does not cover memory that a program asks for and fills with code
itself, and two programs in every boot chain do that. shim allocates memory, copies GRUB
into it and jumps there. GRUB carries its modules, which are code, in a section that is not
executable, and links them into memory it allocates.

| Choice | Effect |
|---|---|
| **A. Code memory only** (chosen) | Memory a program allocates as `EfiLoaderCode` or `EfiBootServicesCode` is writable and executable. All other memory is not executable. The firmware's own pages, and programs it loads, keep the strict rule |
| B. All memory programs allocate | Also covers old boot loaders that put code in data memory. Nearly all RAM is then executable |
| C. None | Strictest. A program would need `EFI_MEMORY_ATTRIBUTE_PROTOCOL` to run code it loaded. Ubuntu's report says some arm64 shims crash when that protocol is there |

Such memory becomes data again when it is given back. Whether
all three distributions work with A is known only in step 8.

## D14 — What the device tree reader answers

The firmware needs a dozen kinds of facts, all of which one pass finds. So the core has one
call that writes them all as records of eight words, and not one call for each question. It
decodes every property itself: Rust gets numbers, and the place of each node's name.

One promise is then kept in an empty way. `DeviceTree.Promise.values_inside` says that every
range of a property's value the reader hands out lies inside the tree. It hands out none. The
statement stays, for a reader that would.

## D16 — Page tables

The brief asks for 4 KiB granules. Mapping all RAM in single 4 KiB pages would take 2 MiB of
tables for each GiB of RAM, from memory that must be found before there is a memory map. With
entries of 1 GiB and 2 MiB where they fit, 64 tables inside the image are enough, and the
number does not grow with RAM. Changing the permissions of a program's pages in step 4 means
dividing a larger entry that is in use, by the architecture's break-before-make sequence. So
startup divides the entries at both ends of the image, and no later change touches an entry that
maps the running code. The tables are now 128, for the ends of programs. A
table that was needed once stays where it is, so changing a range again needs no other.

## D18 to D20 — How memory is kept

One table answers every question: a run says where its pages are, what they are for, whose they
are, and what was asked for. Runs that touch and are alike are joined, so free memory is never
in more pieces than it must be. There is no second record that could disagree with the map, and
nothing about memory is kept in the memory itself, where a program could overwrite it.

A block of the pool therefore takes at least one page and one entry of the map, as in U-Boot's
pool. That costs memory for small blocks, and a program that holds about a thousand of them
fills the map. It buys the simplest proof and no header to corrupt. Step 8 counts what the
distributions' boot loaders hold. The two types in `rust/lean-boot-memory` are all that the
firmware sees, so Cada's allocator can replace the core behind them.

A 64 KiB frame that holds memory of a kind the rule names holds nothing else. To free part of
such a frame would break that, so a program frees all it asked for, or nothing.

## D22 to D24 — Handles and programs

A handle is a counter's value and never an address, so a closed handle stays unknown for ever,
and a program cannot make the firmware follow a wild pointer by passing one. That is stronger
than Cada's generations, which wrap, and needs less: a table with one row for each protocol.

`ReinstallProtocolInterface` changes an interface while the handle stays open. Taking the
protocol away and putting it back would close a handle that has no other, so the table needs a
call for it. The list of promises did not have it. The promise now covers the new call in the
same way as the others, and none of the old statements is weaker.

A program is copied, relocated, and only then made executable, one part at a time, with the
caches cleaned. Pages between parts are zero and are data. What the loader decides is a plan of
copies and relocations, proved for any file; Rust carries the plan out.

## D25 and D26 — Time

A guest that waits sleeps until its next timer, so Odo's processors are free. The exception is an
event whose function has to be asked, of type `EVT_NOTIFY_WAIT`: while a program waits for one,
the function is called 100 times a second, because nothing else says when it would signal.

UEFI also names `TPL_HIGH_LEVEL` for functions, for the processor's own interrupts. The
firmware would then have to run a program's code with interrupts masked, for no program we know
of. A program can still raise its own level that far.

## D27 — Pointers

The page tables already say what each page is, so they answer whether a program's pointer can be
used. A range is accepted if every page of it is memory that may be read, or written if the call
writes, and if it is not the firmware's own data, where its state and page tables are. A bad
pointer gives a status and no fault. [`SERVICES.md`](SERVICES.md) lists it call by call. The
module is `rust/lean-boot/src/pointers.rs`, and no other code in the firmware turns a program's
address into a reference.

## D30 to D32 — Page tables

A core that only planned the mappings would leave the tables to Rust, and the promise that
nothing is both writable and executable would then be about a plan. So the core writes the
tables, and the promises are about what the processor finds when it walks them. They are a new
list, `Mapping.Promise`; none of the older lists changed.

One store is left out. When an entry that the processor may hold comes to name a table, Arm
wants the old one gone first, which takes instructions that Lean has no words for. The core
fills the new table and says which entry must name it. The Rust face stores that entry after
every call, refused ones too, and its proof counterpart is `carry`. Every other store only
changes the rights of an address, puts something where there was nothing, or takes something
away, and a flush after the call is enough.

The Rust that this replaces mapped a device if nothing else was mapped there. RAM that nobody may
map, a part of a page at the edge of RAM and the page below the firmware's stack are not mapped
either, so a device tree could have put a device there. The core refuses all three. Only the
guest itself was ever at stake.

The core keeps 1,536 words of its own beside the tables, 12 KiB. The firmware's parts, the ranges
of RAM and which entry names each table are in them.

## Open points that need no answer now

- **HII protocols.** EBBR requires the HII database and string protocols, for the UEFI shell
  and for compliance tests. The brief asks for whatever EBBR requires, so step 7 builds them.
  They would be the largest interface that no boot path we know of uses, so leaving them out
  as a third known gap would make the firmware smaller.
- **Which clock Odo gives a guest** (gap G6 of the platform contract).

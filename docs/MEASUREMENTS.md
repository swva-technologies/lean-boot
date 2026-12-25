<!-- SPDX-License-Identifier: MIT -->
# Measurements

Instruction counts are not times. They come from QEMU 8.2.2 with `-cpu cortex-a76` and
`-icount shift=0`, and `scripts/test_firmware.py` prints them. Compilers: Lean 4.37.1's own
clang for a core, Rust 1.94.1 for the rest, both optimizing. All counts and sizes were taken again
for version 0.6.1, which brought this Lean. The version in a heading is the one that brought the core.

## The device tree reader, the pilot (version 0.2.0)

| | Compiled from Lean | Written directly in Rust |
|---|---|---|
| Instructions to read a tree of 1,918 bytes with 15 findings | 16,246 | 21,354 |
| Machine code | 11,264 bytes, linked alone | 7,096 bytes |
| Rounds of all loops, on any input | at most 8,650,752, proved | not proved |

The tree is modeled on that of QEMU's `virt` board, with a pool added. The Rust version was
written to be clear, not tuned, so its count is no limit of what Rust can do. Both give the
specification's answer for 4,003 trees, of which 4,000 are corrupted from a fixed seed.
Finding a tree's size from its first eight bytes takes the core 29 instructions.

**Proof effort.**

| Part | Lines |
|---|---|
| Specification | 404 |
| Running core | 365, and 217 that later cores share |
| Proofs | 2,945 in 130 theorems, 144 lines of them about text and shared |

Checking the whole Lean side from nothing takes 55 seconds on four processors. That is about
five lines of proof for each line of core.
Most of the effort was one time: how to compile without Lean's runtime, how to count the
rounds of nested loops, and how to compare text. The part that will come back with each
parser is the walk over nodes, about 1,000 lines here.

**Conclusion.** The method does not cost too much at run time, and the parsers to come can
use the same loop, memory and text parts. The proof effort is the cost to watch: FAT and the
program loader are larger than this reader.

## The memory map (version 0.3.0)

Instructions for one call. The large map has 1,002 entries, nearly all it can hold, and the
free memory is below all the others. So a call looks at every entry, and moves nearly all of
them if their number changes.

| | Small map (4 entries): from Lean | in Rust | Large map (1,002 entries): from Lean | in Rust |
|---|---|---|---|---|
| Allocate a page | 361 | 373 | 48,265 | 23,327 |
| Free it | 252 | 290 | 39,174 | 28,234 |
| Allocate a block | 359 | 361 | 48,263 | 23,315 |
| Free it | 215 | 270 | 33,149 | 25,220 |
| Refuse an old map key | 36 | 25 | 36 | 25 |
| Read every entry | 174 | 49 | 39,096 | 5,538 |

On a large map the core takes 1.3 to 2.1 times as many instructions to allocate and free. After
a change it tries to join every later entry, where the Rust version tries only the two beside it.
Reading the map costs 39 instructions an entry, because each entry is a call that stores its
answer in words.

| | |
|---|---|
| Machine code of the core | 3,335 bytes, linked alone |
| Rounds of all loops in one call of a program, on any input | at most 3,072, proved |
| The same to take a range for the firmware at startup | at most 3,149,825, proved. It needs that many only if the range is in as many pieces as there are entries |

Both versions give the specification's answer to 22,406 calls in 240 lives of a map, made from a
fixed seed. After each call the whole map is compared, by a checksum.

**Proof effort.** 299 lines of specification, 329 of running core, and 4,541 of proofs in 182
theorems: about 14 lines of proof for each line of core, against 8 for the reader without the
parts that cores share. About a quarter, `Start` and `Safe`, prove the promises of the
specification. The rest is about lists of runs, and that the core does what the specification
says. Checking the whole Lean side from nothing takes 60 seconds on
four processors.

## Handles and the program loader (version 0.4.0)

Instructions for one call.

| | Small table (4 protocols): from Lean | in Rust | Large table (500): from Lean | in Rust |
|---|---|---|---|---|
| Make a handle | 43 | 22 | 43 | 22 |
| Add a protocol to it | 158 | 92 | 11,070 | 6,044 |
| Find that protocol | 110 | 72 | 4,574 | 3,048 |
| Take it away | 112 | 98 | 4,576 | 4,066 |
| Refuse a closed handle | 144 | 94 | 9,072 | 6,542 |

| A program of 5 parts and 5 words to relocate | From Lean | in Rust |
|---|---|---|
| Read its headers | 1,141 | 1,814 |
| Find every word | 639 | 771 |

| | Handles | Loader |
|---|---|---|
| Machine code of the core, linked alone | 1,076 bytes | 3,160 bytes |
| Rounds of all loops in one call, on any input, proved | at most 1,024 | at most 97 for the headers, and at most the file's size plus 1 for each word |
| Specification, lines | 98 | 215 |
| Running core, lines | 116 | 160 |
| Proofs, lines | 1,182 in 50 theorems | 1,558 in 40 theorems |

The cores also share 98 lines of code and 242 of proof about text and rows of numbers. Both
versions of each give the specification's answers: to 17,920 calls on tables of handles, and for
4,003 programs, of which 4,000 are corrupted from a fixed seed.

## The page tables (version 0.5.0)

Instructions for one call, for 1 GiB of RAM, in the order in which the firmware makes them.

| | From Lean | in Rust |
|---|---|---|
| Start | 728 | 5,351 |
| Map the RAM | 207 | 157 |
| Place the firmware, which takes two tables | 17,742 | 4,858 |
| Map the first device, which takes two tables | 7,943 | 3,471 |
| Divide memory for 256 pages, which takes two tables | 16,057 | 3,823 |
| Make 256 pages code | 25,278 | 12,403 |
| Make one page data | 751 | 380 |
| Look at one byte | 144 | 93 |
| Look at 1 MiB | 17,728 | 11,309 |

The core takes 1.3 to 4.2 times as many instructions. It fills a new table with bounds checked at
each step and an entry made from its parts each time, where the Rust version keeps the parts. At
the start it is the other way round, because the Rust version clears its list of RAM ranges. The
core looks at pages one by one where the whole range is in small pages, and so does the Rust
version. A pointer from a program takes one look for each page it covers.

| | |
|---|---|
| Machine code of the core | 5,336 bytes, linked alone |
| Rounds of all loops in one call, on any input | at most 647,722, proved |
| The same to start | at most 512, proved |
| Specification, lines | 296 |
| Running core, lines | 398 |
| Proofs, lines | 5,047 in 209 theorems |

Both versions give the specification's answers to 12,362 calls in 120 lives of page tables, made
from a fixed seed. After each call, how five pages may be used is read from the entries as the
processor reads them, and compared too.

## Virtio (version 0.6.0)

Instructions for one call.

| A queue of 64 descriptors | From Lean | in Rust |
|---|---|---|
| Start | 2,410 | 44 |
| Make the first request, of three buffers | 214 | 284 |
| Make the last, with 20 pending | 410 | 444 |
| See that nothing is new | 55 | 29 |
| Take a completion | 79 | 45 |
| Refuse a false one | 62 | 26 |

| What devices state | From Lean | in Rust |
|---|---|---|
| Check a transfer | 29 | 46 |
| Find its sector | 21 | 20 |
| Judge a completion | 22 | 17 |
| Read a key of 6 bytes | 137 | 265 |

A start clears the memory of all 64 requests, once for each queue.

| | Queue | What devices state |
|---|---|---|
| Machine code of the core, linked alone | 1,208 bytes | 1,408 bytes |
| Rounds of all loops in one call, on any input, proved | at most 64 | none |
| Specification, lines | 140 | 239 |
| Running core, lines | 143 | 142 |
| Proofs, lines | 1,585 in 63 theorems | 426 in 25 theorems |

Both versions of each give the specifications' answers: 9,360 for queues whose backend writes what
it likes, and 12,600 for what devices state.

**What the devices cost.** An access of a device's register is an exit from the guest, so QEMU's own
trace counts them. The numbers vary a little from run to run.

| | Accesses of virtio registers |
|---|---|
| A start with three disks, a console and entropy, and an end with nothing to boot | 263, and 7 of `QueueNotify`. 96 of the first look at the board's 32 slots |
| 739 requests to disks, in the part of the test program about disks | 310 of `QueueNotify` and 249 of `InterruptACK` |

Several requests at a time so take fewer than one of each per request. Each interrupt also takes
two accesses of the interrupt controller.

## The firmware (version 0.6.0)

| | Bytes |
|---|---|
| Image file | 282,704 |
| Memory it takes, `image_size` | 1,179,648 |
| of that, page tables | 524,288 |
| of that, what their core remembers | 12,288 |
| of that, stacks and their guard page | 274,432 |
| Outside of it, for each disk | 266,240 |
| for the console, and for entropy | 12,288 and 4,096 |

A program runs on the firmware's stack of 256 KiB. UEFI asks for 128 KiB.

On QEMU's `virt` board with 1 GiB of RAM and no devices, 6 of the 128 page tables are used at the
start.

**The test program.** It makes 1,715 checks on QEMU's `virt` board, and more in sessions in which a
script types. The 1,119 of them that need no device were also made, by hand, on an emulated
Raspberry Pi 5, whose interrupt controller is a GIC-400. All pass on both.

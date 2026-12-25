<!-- SPDX-License-Identifier: MIT -->
# Measurements

Instruction counts are not times. They come from QEMU 8.2.2 with `-cpu cortex-a76` and
`-icount shift=0`, and `scripts/test_firmware.py` prints them. Compilers: Lean 4.28.0's own
clang for a core, Rust 1.94.1 for the rest, both optimizing.

## The device tree reader, the pilot (version 0.2.0)

| | Compiled from Lean | Written directly in Rust |
|---|---|---|
| Instructions to read a tree of 1,918 bytes with 15 findings | 16,678 | 21,358 |
| Machine code | 11,496 bytes, linked alone | 7,096 bytes |
| Rounds of all loops, on any input | at most 8,650,752, proved | not proved |

The tree is modeled on that of QEMU's `virt` board, with a pool added. The Rust version was
written to be clear, not tuned, so its count is no limit of what Rust can do. Both give the
specification's answer for 4,003 trees, of which 4,000 are corrupted from a fixed seed.
Finding a tree's size from its first eight bytes takes the core 19 instructions.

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
| Allocate a page | 391 | 367 | 52,287 | 23,321 |
| Free it | 273 | 288 | 42,189 | 28,232 |
| Allocate a block | 392 | 356 | 52,288 | 23,310 |
| Free it | 238 | 262 | 37,164 | 25,212 |
| Refuse an old map key | 35 | 19 | 35 | 19 |
| Read every entry | 172 | 47 | 39,094 | 5,536 |

On a large map the core takes 1.3 to 2.2 times as many instructions to allocate and free. After
a change it tries to join every later entry, where the Rust version tries only the two beside it.
Reading the map costs 39 instructions an entry, because each entry is a call that stores its
answer in words.

| | |
|---|---|
| Machine code of the core | 3,428 bytes, linked alone |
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
| Make a handle | 42 | 19 | 42 | 19 |
| Add a protocol to it | 161 | 90 | 11,073 | 6,042 |
| Find that protocol | 108 | 68 | 4,572 | 3,044 |
| Take it away | 117 | 100 | 4,581 | 4,068 |
| Refuse a closed handle | 145 | 91 | 9,569 | 6,539 |

| A program of 5 parts and 5 words to relocate | From Lean | in Rust |
|---|---|---|
| Read its headers | 1,230 | 1,817 |
| Find every word | 816 | 744 |

| | Handles | Loader |
|---|---|---|
| Machine code of the core, linked alone | 1,100 bytes | 3,748 bytes |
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
| Start | 1,117 | 5,351 |
| Map the RAM | 201 | 157 |
| Place the firmware, which takes two tables | 15,938 | 4,858 |
| Map the first device, which takes two tables | 8,924 | 3,471 |
| Divide memory for 256 pages, which takes two tables | 14,006 | 3,823 |
| Make 256 pages code | 25,212 | 12,403 |
| Make one page data | 695 | 380 |
| Look at one byte | 146 | 93 |
| Look at 1 MiB | 17,985 | 11,309 |

The core takes 1.3 to 3.7 times as many instructions. It fills a new table with bounds checked at
each step and an entry made from its parts each time, where the Rust version keeps the parts. At
the start it is the other way round, because the Rust version clears its list of RAM ranges. The
core looks at pages one by one where the whole range is in small pages, and so does the Rust
version. A pointer from a program takes one look for each page it covers.

| | |
|---|---|
| Machine code of the core | 4,880 bytes, linked alone |
| Rounds of all loops in one call, on any input | at most 647,722, proved |
| The same to start | at most 512, proved |
| Specification, lines | 296 |
| Running core, lines | 398 |
| Proofs, lines | 5,047 in 209 theorems |

Both versions give the specification's answers to 12,362 calls in 120 lives of page tables, made
from a fixed seed. After each call, how five pages may be used is read from the entries as the
processor reads them, and compared too.

## The firmware (version 0.5.0)

| | Bytes |
|---|---|
| Image file | 199,392 |
| Memory it takes, `image_size` | 1,093,632 |
| of that, page tables | 524,288 |
| of that, what their core remembers | 12,288 |
| of that, stacks and their guard page | 274,432 |

A program runs on the firmware's stack of 256 KiB. UEFI asks for 128 KiB.

On QEMU's `virt` board with 1 GiB of RAM, 6 of the 128 page tables are used at the start, and
the memory map has 6 of its 1,024 entries.

**The test program.** It makes 1,146 checks, on QEMU's `virt` board and, by hand, on an emulated
Raspberry Pi 5, whose interrupt controller is a GIC-400. All pass on both.

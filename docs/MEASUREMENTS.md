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

## The firmware (version 0.2.0)

| | Bytes |
|---|---|
| Image file | 30,968 |
| Memory it takes, `image_size` | 397,312 |
| of that, page tables | 262,144 |
| of that, stacks and their guard page | 77,824 |
| of that, the device tree reader's words | 16,640 |

On QEMU's `virt` board with 1 GiB of RAM, 5 of the 64 page tables are used.

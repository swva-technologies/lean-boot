<!-- SPDX-License-Identifier: MIT -->
# Measurements

Instruction counts are not times. They come from QEMU 8.2.2 with `-cpu cortex-a76` and
`-icount shift=0`, and `scripts/test_firmware.py` prints them. Compilers: Lean 4.37.1's own
clang for a core, Rust 1.94.1 for the rest, both optimizing. All counts and sizes of the
older cores were taken again for version 0.6.1, which brought this Lean. The version in a heading is the one that brought the core.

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
| A start with three disks, a console and entropy, and an end with nothing to boot | 275, and 19 of `QueueNotify`. 96 of the first look at the board's 32 slots. 12 reads of the disks are among them |
| 739 requests to disks, in the part of the test program about disks | 310 of `QueueNotify` and 249 of `InterruptACK` |

Several requests at a time so take fewer than one of each per request. Each interrupt also takes
two accesses of the interrupt controller.

## Disks and files (version 0.7.0)

Instructions for the whole of each task.

| | From Lean | in Rust |
|---|---|---|
| Sum 1,024 bytes of partition entries with CRC-32 | 28,581 | 7,699 |
| Read a GPT header and 8 entries, without the sums | 4,656 | 3,647 |
| Read the first sector of a FAT16 volume | 433 | 187 |
| Follow a chain of 1,000 clusters | 71,401 | 61,726 |
| Read every entry of a directory with 5 files | 6,957 | 6,385 |
| Compare each with a name | 490 | 145 |

CRC-32 is the one to know: the core works on a bit at a time, 28 instructions for each byte, and the
Rust version, which looks bytes up in a table of 16 values, takes 7.5. The usual table of 128
entries has 16 KiB, so its sum takes about 460,000 instructions, each time a disk is looked at.

| | CRC-32 | Partitions | FAT | Names |
|---|---|---|---|---|
| Machine code of the core, linked alone | 192 bytes | 3,892 bytes | 2,088 bytes | 3,120 bytes |
| Rounds of all loops in one call, on any input, proved | one for each byte | at most 1,049,600, for 1,024 partitions, each compared with those before it | at most 8,388,608, the most links of any chain | at most the slots of the directory plus 558 |
| Specification, lines | 28 | 156 | 223 | 157 |
| Running core, lines | 37 | 148 | 184 | 185 |
| Proofs, lines | 141 in 8 theorems | 1,483 in 64 | 2,216 in 64 | 1,045 in 43 |

That is about 9 lines of proof for each line of core. Both versions of each give the specifications'
answers, for 4,000 partition tables, 4,000 FAT volumes and 6,457 directories, most of them corrupted
from a fixed seed.

**What a start costs.** Looking for a table takes four reads on a disk that has none. With four disks and
seven FAT volumes on them, the firmware makes 19 reads before it is ready.

## Variables, the boot order, load options and dates (version 0.8.0)

Instructions for one call.

| A store of 20 variables | From Lean | in Rust |
|---|---|---|
| Write one more, of 64 bytes | 4,973 | 5,089 |
| Find it | 4,077 | 4,706 |
| Find what follows the first | 297 | 335 |
| Write the first one again | 5,479 | 2,345 |
| Add 4 KiB to it | 59,697 | 29,538 |
| Take it away | 4,141 | 4,784 |

| | From Lean | in Rust |
|---|---|---|
| Choose the third thing to try | 193 | 23 |
| Read a load option of 60 bytes | 388 | 116 |
| Turn the last second of the clock into a date | 1,684 | 1,408 |
| And back | 1,558 | 1,520 |

A variable is changed by writing it again after the last one and closing the gap, so that a call that
fails has changed nothing.

| | Variables | Boot order | Load options | Dates |
|---|---|---|---|---|
| Machine code of the core, linked alone | 3,900 bytes | 156 bytes | 472 bytes | 1,264 bytes |
| Rounds of all loops in one call, on any input, proved | at most 36,866 | none | at most half the bytes of the option and 16,384 | at most 148 |
| Specification, lines | 112 | 42 | 58 | 78 |
| Running core, lines | 206 | 32 | 58 | 87 |
| Proofs, lines | 2,193 in 112 theorems | 268 in 7 | 428 in 17 | 501 in 31 |

That is about 9 lines of proof for each line of core. Both versions of each give the specifications'
answers: to 9,500 calls on stores of variables, and to 4,381 questions about boot orders, load options and dates.

The counts of the older tables are from the versions in their headings. Since x18 is kept free
(D52), they are within 1 % of that for all but some very small calls, which take up to 3 instructions
more or less. The loader takes 24 more for the headers, because it also reads the alignment (D51).

## HII packages (version 0.8.1)

Instructions for one call, on a list with one package of 100 strings.

| | From Lean | in Rust |
|---|---|---|
| Check all of the list | 29,416 | 22,532 |
| Find its package of strings | 423 | 94 |
| Find the first string | 910 | 429 |
| Find the last one | 29,029 | 21,618 |

| | |
|---|---|
| Machine code of the core, linked alone | 7,079 bytes |
| Rounds of all loops in one call, on `n` bytes, proved | at most 5 n + 16 |
| the same, to find a string | at most 65,536 (4 n + 8) |
| Specification, lines | 376 |
| Running core, lines | 330 |
| Proofs, lines | 3,516 in 133 theorems |

That is about 11 lines of proof for each line of core. Finding a string has the larger bound because a number can be
the same as another one, and so on for 65,535 numbers. Only a program that makes such a package pays for it.
Both versions give the specification's 18,620 answers, among them those for packages with bytes changed.

## Windows for DMA (version 0.10.0)

| | Version 0.9.0 | Version 0.10.0 |
|---|---|---|
| Instructions of the reader for its tree of 1,918 bytes, compiled from Lean | 16,246 | 16,533 |
| the same, written directly in Rust | 21,354 | 21,996 |
| Instructions until the first program, Debian 13 | 8,222,724 | 8,228,783 |
| Ubuntu 24.04 | 8,030,101 | 8,036,160 |
| Fedora 45 | 8,158,712 | 8,164,771 |
| Accesses of device registers until then | 2,589, 2,636 and 2,584 | the same |
| Image file | 510,224 bytes | 514,320 bytes |
| Memory, `image_size` | 1,472 KiB | 1,476 KiB |

The reader's specification has 447 lines now, its core 402 and its proofs 3,026. The core and the version in Rust give the
specification's answer for 4,004 trees, one of them with windows.

## The start of three distributions (version 0.9.0)

`scripts/measure.py` prints these, for QEMU's `virt` board with one processor, 1 GiB of RAM, one disk, a console and entropy.
The processor's performance counter counts the instructions (D60), and QEMU's own trace the accesses of device
registers. They cover everything the guest executes: the firmware, and after the first program has started, shim and
GRUB too. A second run gave Ubuntu the same accesses, and nearly the same instructions.

| To the start of the first program, shim | Debian 13 | Ubuntu 24.04 | Fedora 45 |
|---|---|---|---|
| Instructions | 8,222,724 | 8,030,101 | 8,158,712 |
| Accesses of device registers | 2,589 | 2,636 | 2,584 |
| of them, the debug console, which Odo does not have | 2,308 | 2,347 | 2,307 |
| of them, virtio | 224 | 228 | 222 |
| of them, the interrupt controller | 56 | 60 | 54 |
| of them, `QueueNotify`, which is one of virtio's | 15 | 17 | 14 |

| To the end of boot services | Debian 13 | Ubuntu 24.04 | Fedora 45 |
|---|---|---|---|
| Instructions | 7,265,372,429 | 3,851,865,096 | 3,365,706,739 |
| Accesses of device registers | 12,997 | 5,683 | 6,633 |
| of them, virtio | 5,350 | 1,652 | 2,126 |
| of them, the interrupt controller | 5,182 | 1,484 | 1,958 |
| of them, `QueueNotify`, which is one of virtio's | 2,575 | 726 | 963 |

`QueueNotify` has a row of its own because it does not reach Odo's monitor (section 10 of the contract).

**Budgets.** The maintainer agreed to them on 25 December 2026, at about 25 % above these numbers (D61), and CI fails above them.

| | Now, at most | Budget |
|---|---|---|
| Image file | 510,224 bytes | 640 KiB |
| Memory, `image_size` | 1,472 KiB | 1,840 KiB |
| Instructions until the first program | 8,222,724 | 10,300,000 |
| Accesses of device registers until then, without the debug console | 289 | 360 |

What comes later is mostly the work of shim and GRUB, so it is recorded and has no budget.

In samples of
Ubuntu's start, about 12 % of the instructions between the two ends were the firmware's own. Most of the rest were GRUB's.

| How full the firmware's tables get, at most | Debian 13 | Ubuntu 24.04 | Fedora 45 | Room |
|---|---|---|---|---|
| Entries in the memory map | 88 | 102 | 131 | 1,024 |
| Page tables | 19 | 17 | 21 | 128 |
| Protocols, when boot services end | 25 | 27 | 31 | 512 |
| Bytes of variables, when boot services end | 7,224 | 2,208 | 2,224 | 65,536 |

The map and the page tables differ by one or two from run to run.

## The firmware (version 0.9.0)

| | Bytes |
|---|---|
| Image file | 510,224 |
| of that, about, the HII protocols | 74,000 |
| of that, the runtime part | 9,000 |
| Memory it takes, `image_size` | 1,507,328 |
| of that, page tables | 524,288 |
| of that, what their core remembers | 12,288 |
| of that, stacks and their guard page | 274,432 |
| of that, the cache for FAT and words for partition tables | 102,656 |
| Outside of it, the runtime part and the variables | 196,608 |
| while it looks for partitions | 528,384 |
| for each disk | 266,240 |
| for the console, and for entropy | 12,288 and 4,096 |

A program runs on the firmware's stack of 256 KiB. UEFI asks for 128 KiB.

On QEMU's `virt` board with 1 GiB of RAM and no devices, 6 of the 128 page tables are used at the
start.

**The test program.** It makes 4,608 checks on QEMU's `virt` board, 2,494 of them about partitions,
files and programs that come from files, 235 about HII, and 46 of the runtime services at new addresses. It makes more in sessions in which a script types, and on
disks that are damaged from fixed seeds or fail. `scripts/test_hostile.py` starts the firmware 720 times more, with input that is hostile. The 1,119 of them that need no device were also made, by hand, on an emulated
Raspberry Pi 5, whose interrupt controller is a GIC-400. All passed on both, there with version
0.6.0.

## The first units in one layout (version 0.10.1)

The whole Lean side, from nothing, on four processors, with nothing else running. Two runs of each, taken in turn.

| | Files as before | Six units moved |
|---|---|---|
| Time | 89.2 s and 88.0 s | 89.4 s and 90.0 s |
| Time of all processors | 325 s and 321 s | 326 s and 325 s |

With the version number put back to 0.10.0, the image is byte for byte the one of 0.10.0, so nothing of what runs has changed.

## All units in one layout (version 0.10.5)

The same measurement for the whole move, taken later, when the machine was slower.

| | Files as in 0.10.0 | All units moved |
|---|---|---|
| Time | 111.0 s and 103.0 s | 129.7 s and 121.9 s |
| Time of all processors | 404 s and 378 s | 403 s and 375 s |

The work is the same, and it takes about 19 s longer on four processors. A unit has fewer and longer files than before,
so less of it is checked at the same time.

## Small blocks (version 0.11.0)

Blocks of at most 4 KiB share regions (D70). The numbers of version 0.10.5 are those of 0.9.0 and 0.10.0 above.

| Entries in the memory map, at most, of 1,024 | Debian 13 | Ubuntu 24.04 | Fedora 45 |
|---|---|---|---|
| Version 0.10.5 | 88 | 102 | 131 |
| Version 0.11.0 | 31 | 32 | 43 |
| Version 0.10.5, a prototype with Secure Boot on | 655 | 980 | 1,042 |
| Version 0.11.0, a prototype with Secure Boot on | 32 | 32 | 45 |

With Secure Boot on, Debian and Ubuntu take two regions and Fedora three. With it off, each takes two.

| | Version 0.10.5 | Version 0.11.0 |
|---|---|---|
| Instructions until the first program, Debian 13 | 8,228,783 | 8,411,523 |
| Ubuntu 24.04 | 8,036,160 | 8,215,360 |
| Fedora 45 | 8,164,771 | 8,347,511 |
| Accesses of device registers until then, without the debug console | 281, 289 and 277 | the same |
| Image file | 514,320 bytes | 518,736 bytes |
| Memory, `image_size` | 1,476 KiB | 1,704 KiB |

All are within the budgets. The first small block of a kind takes 136,737 instructions, nearly all of them to set up its region. After 1,000 others, a block
takes 229 instructions, and 238 to free it. The map alone takes 48,266 and 33,152 when it has 1,002 entries.
The books of the eight regions take 224 KiB of the memory.

**Proof effort.** The specification has 161 lines, the core 28, and the proofs 1,087. What Cada proves of its heap is not
proved again.

**Fedora on a slow emulator.** On the machine that these were taken on, Fedora's `systemd` gave up waiting for its disk after 90
seconds, with version 0.10.5 as with 0.11.0, side by side. With `-icount shift=0`, where instructions make the guest's time pass, it came to its login prompt with
Secure Boot on and off.

## SHA-256 (version 0.11.1)

Since version 0.14.1 part of the specification, core and proofs counted here is in Lean-sha256 (D79). The linked code is the same.
Version 0.15.1 replaced the core's inner loop (D80), and its numbers are [further down](#a-block-in-one-step-version-0151).

The firmware does not use it yet, so its image differs from the one of 0.11.0 in the version number only.

| Instructions | From Lean | in Rust |
|---|---|---|
| Hash 32 bytes | 5,410 | 5,588 |
| Hash 1 MiB, in pieces of 4 KiB | 82,490,363 | 61,964,921 |

That is 79 for each byte, and 59 in Rust. The boot loaders of the three distributions have 0.98 to 1.04 million bytes to hash, so each takes about
77 to 82 million. A start until the first program takes 8.2 to 8.4 million today. Row 10.4 of the plan measures the check
as a whole, and it needs a budget of its own.

| | |
|---|---|
| Machine code of the core, linked alone | 1,784 bytes, and 252 of constants |
| Rounds of all loops in one call, on any input, proved | none to start, one for each byte and 32 for each block to go on, 64 to finish |
| Specification, lines | 162 |
| Running core, lines | 234 |
| Proofs, lines | 1,260 in 66 theorems |

Both versions give the specification's answers to 17,287 questions. They are messages of each length up to 256 bytes, and those of
up to 130 bytes are cut at each place. NIST's example of a million letters comes out right too, in pieces of 1,000, 125, 8 and 1 byte.

## What is hashed, and the list of hashes (version 0.11.2)

The firmware does not use them yet, so its image differs from the one of 0.11.1 in the version number only.

| Instructions | From Lean | in Rust |
|---|---|---|
| Find what is hashed of a signed program | 278 | 153 |
| Find the last of 100 hashes | 6,045 | 2,468 |
| Look for a hash that is not among 100 | 5,880 | 2,281 |

Beside the 77 to 82 million for hashing a boot loader, these do not count.

| | What is hashed | The list |
|---|---|---|
| Machine code of the core, linked alone | 336 bytes | 1,708 bytes |
| Rounds of all loops in one call, on any input, proved | none | one for each 48 bytes of the list |
| Specification, lines | 65 | 32 |
| Running core, lines | 43 | 43 |
| Proofs, lines | 413 in 21 theorems | 388 in 25 theorems |

Both versions give the specification's answers to 7,185 questions about files and 1,939 about lists. The files have every kind of header, are cut
at the places that matter, and state signatures that fit and that do not. The lists are whole, damaged in each field of the header, or
of another size than they say.

## Secure Boot (version 0.12.0)

Each image has a list with one hash, that of the distribution's shim. The numbers are taken as those of version 0.9.0.

| Until the first program | Debian 13 | Ubuntu 24.04 | Fedora 45 |
|---|---|---|---|
| Instructions, without a list | 8,413,498 | 8,217,335 | 8,349,486 |
| Instructions, with Secure Boot | 90,261,089 | 85,137,121 | 89,880,221 |
| Accesses of device registers without the debug console, both | 281 | 289 | 277 |

The budget with Secure Boot is 113,000,000 instructions, about 25 % above the most (D73). The one without it stays (D61).

| Until the end of boot services | Debian 13 | Ubuntu 24.04 | Fedora 45 |
|---|---|---|---|
| Instructions, without a list | 7,261,745,652 | 3,850,883,880 | 3,354,529,623 |
| Instructions, with Secure Boot | 14,503,584,107 | 10,847,880,026 | 11,675,699,633 |
| Entries in the memory map, at most, with Secure Boot | 32 | 32 | 45 |

The firmware's check is about 80 million of that. The rest, 7 to 8 thousand million, comes after shim has started: with Secure Boot on, shim and GRUB check the signatures of
GRUB and of the kernel by their own code.

| | Version 0.11.2 | Version 0.12.0 |
|---|---|---|
| Image file | 518,736 bytes | 531,024 bytes |
| Memory, `image_size` | 1,704 KiB | 1,716 KiB |

Both are within the budgets. One page of the file is the list's.

## Signatures (version 0.12.1)

The firmware does not use the core yet. With the version number put back, its image is that of 0.12.0, byte for byte.

| Instructions | From Lean | in Rust |
|---|---|---|
| Check a signature of a message of 35 bytes | 10,901,619 | 11,247,917 |

How many it takes depends on the signature, because the chains that are left to go have different lengths. The proved limit is on rounds, and 32 of
them are one block of SHA-256. This signature took 2,059 blocks, and the limit allows about twice as many.

| | |
|---|---|
| Machine code of the core, beside that of SHA-256 | 5,744 bytes |
| Rounds of all loops in one call, on any input, proved | at most 132,824, and for a message of `n` bytes `n` more, and 32 for each 64 bytes of `n + 120` |
| Specification, lines | 142 |
| Running core, lines | 267 |
| Proofs, lines | 1,379 in 91 theorems |

Both versions give the specification's answers to 16 questions about one signature, with a change in each of its parts, and NIST's answers to 82 more, of which 58 are yes.
The numbers since version 0.15.1 are [further down](#a-block-in-one-step-version-0151).

## A signed list (version 0.13.0)

The image allows nothing by itself. A second disk has a signed list with one hash, that of the distribution's shim.

| Until the first program | Debian 13 | Ubuntu 24.04 | Fedora 45 |
|---|---|---|---|
| Instructions, without Secure Boot | 8,421,481 | 8,225,318 | 8,357,469 |
| Instructions, with a signed list | 103,860,435 | 98,346,962 | 103,401,318 |
| Accesses of device registers without the debug console, without Secure Boot | 281 | 289 | 277 |
| The same, with a signed list and its disk | 389 | 397 | 385 |

The budget with Secure Boot stays at 113,000,000 instructions, and has 490 accesses, about 25 % above the most (D75).

| Instructions | From Lean | in Rust |
|---|---|---|
| Look at what surrounds a signed list | 234 | 137 |

| | Version 0.12.1 | Version 0.13.0 |
|---|---|---|
| Image file | 531,024 bytes | 543,328 bytes |
| Memory, `image_size` | 1,716 KiB | 1,744 KiB |

Of the memory, 16 KiB are for the file with the list. Both versions of the new core give the specification's answers to 262 questions about files with every kind of size, mark and number.

## Variables on a disk (version 0.13.1)


| Instructions | From Lean | in Rust |
|---|---|---|
| Make a copy of 10 variables of 100 bytes | 83,178 | 66,895 |
| Read it into an empty store | 153,892 | 112,810 |
| Make a copy of 100 variables of 600 bytes, which is nearly the largest | 3,891,593 | 3,240,700 |
| Read it into an empty store | 3,967,687 | 3,290,155 |

Both use the linked store for the variables, and both work out the CRC-32 bit by bit. No disk is part of it.

| | |
|---|---|
| Machine code of the core, beside that of CRC-32 | 3,276 bytes |
| Rounds of all loops in one call, on any input, proved | at most 24,578, with the 12,288 words that the store has for variables. To look at the start of a disk, one for each byte |
| Specification, lines | 116 |
| Running core, lines | 156 |
| Proofs, lines | 1,733 in 84 theorems |

Both versions give the specification's answers to 3,495 questions: about starts of disks, numbers of copies, and 120 lives of a disk with 1,413 starts and 2,011 saves.
A third of the saves are cut off at some word, and 1,660 times a word on the disk is changed, often with the right checksum for the change.

### A start with the disk (version 0.14.0)

From the firmware's first instruction until the first program starts, on QEMU's `virt` board with two small disks more. A disk that is new is read to the end of its first
1 MiB, at each start until something is saved. Accesses are those of device registers without the debug console.

| What the disk for variables has | Instructions | Accesses |
|---|---|---|
| There is no such disk | 7,689,005 | 1,432 |
| Nothing: it is new | 16,850,029 | 1,557 |
| 10 variables of 100 bytes | 8,752,628 | 1,509 |
| the same and `BootNext`, whose removal is saved | 8,988,210 | 1,529 |
| 100 variables of 580 bytes | 12,479,231 | 1,509 |
| the same and `BootNext`, whose removal is saved | 17,061,249 | 1,543 |

The image needs 131,072 bytes more memory only in a guest that has the disk. A save is one write and one flush, so two requests, or three if the copy is larger than 64 KiB.

### A save while the operating system runs (version 0.15.0)

On the same board. The device is started for each save and reset afterwards. The instructions include the looks at a disk that is not done yet, so they differ from one save to the next, and
they are counted by a clock that has a tick for every 16.

| What changes | Requests | Accesses | Instructions |
|---|---|---|---|
| A variable of 100 bytes | 5: three reads, the write and the flush | 40 | 860,000 to 910,000 |
| A variable of 29,000 bytes | 5 | 40 | 2,850,000 to 3,050,000 |
| Nothing: 29,000 bytes that are the same as before | 0 | 0 | 640,000 |

A save takes 2,864 bytes of the caller's stack. UEFI promises a runtime service 8 KiB.

## A block in one step (version 0.15.1)

SHA-256 has its 64 rounds written out now (D80). The versions in Rust are as before, with a loop, and were counted again.

| Instructions | Version 0.14.1 | Version 0.15.1 | in Rust |
|---|---|---|---|
| Hash 32 bytes | 5,410 | 2,837 | 5,442 |
| Hash 1 MiB, in pieces of 4 KiB | 82,490,363 | 40,118,762 | 59,720,480 |
| Check a signature of a message of 35 bytes | 10,901,619 | 5,583,378 | 11,247,921 |

That is 38 for each byte, where it was 79. These are instructions, and nothing was timed on a Raspberry Pi 5.

| Until the first program | Debian 13 | Ubuntu 24.04 | Fedora 45 |
|---|---|---|---|
| Instructions, without Secure Boot | 8,450,047 | 8,253,895 | 8,386,048 |
| Instructions, with a signed list | 55,901,566 | 53,112,998 | 55,644,020 |

With a signed list it was 98 to 104 million in version 0.13.0. The budget for it is 70,000,000 now, about 25 % above the most.

| | SHA-256 | Signatures, beside that of SHA-256 |
|---|---|---|
| Machine code of the core | 8,480 bytes, with no constants apart | 5,744 bytes |
| Rounds of all loops in one call, on any input, proved | none to start and to finish, one for each byte to go on | at most 4,920, and for a message of `n` bytes `n` more |

The rounds are those of the shared loop function, and a block has none any more, so they cannot be compared with those of the older versions.
The image file is 584,928 bytes, and takes 1,784 KiB of memory.

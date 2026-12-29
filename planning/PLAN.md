<!-- SPDX-License-Identifier: MIT -->
# Plan

**Status (29 December 2026, version 0.15.2):** steps 1 to 8 are merged, with the page mapping
core, row 4.6, the move to Lean 4.37.1 (D38) and the core for HII packages, row 7.6. Odo pins
`7222794c0ebe07feedf3882f55293d73aea39c95`, version 0.10.0. Step 9, the design for Secure
Boot and persistent variables, is decided (D62 to D64), and steps 10 and 11 come from it. Of step 10, row 10.1 is merged as commit
`374505d`, version 0.11.0, row 10.2 as `548df7a`, version 0.11.1, row 10.3 as
`71ce73d`, version 0.11.2, row 10.4 as `16c25d8`, version 0.12.0, row 10.5 as `993f88c`, version 0.12.1, and row 10.6 as `c269b59`,
version 0.13.0. Of step 11, row 11.1 is merged as commit `2524789`, version 0.13.1, row 11.2 as `e63b488`, version 0.14.0, and row 11.3 as `6c7c6fa`, version 0.15.0. It is the last row of step 11. Row 10.7 is merged as `9cdfe45`, version 0.14.1, and row 10.9 as `c6bfc33`, version 0.15.1.
Version 0.15.2 belongs to no step. It leaves less C to trust, and checks what is left (D81).
Version 0.10.0 adds what Odo asked for on 26 December 2026, row 8.5 (D65 to D68). Since then the Lean files
moved to one layout (D69), in versions 0.10.1 to 0.10.5. The last of them is commit
`0e0d47fdff60bbe57c62f50477b342cadd87d6fa`, whose image is that of 0.10.0 but for its version number.

Steps run in this order. Each is one or more pull requests and starts when the one above
is merged. A row uses only rows above it. A core goes into the firmware together with its
proof, never before it.

**Done, for the whole project:** unmodified arm64 images of Debian, Ubuntu and Fedora boot
to a login prompt, through shim and GRUB where they use them, and a Linux kernel boots
through its own EFI stub. Each image is pinned by URL and SHA-256.

## What every core owes

1. A specification, `Spec.lean` in its directory of `lean/LeanBoot/`, checked by review against the standard it reads.
2. The running core in `Impl.lean`, and a proof in `Refinement.lean` that the two agree on every
   input.
3. Its promises from [`Promises/Spec.lean`](../lean/LeanBoot/Promises/Spec.lean), proved of the running
   core and listed in `lean/LeanBoot/Promises/Theorems.lean`.
4. The specification's answers replayed against the linked core, on the host and on the
   emulated Cortex-A76.
5. Inputs corrupted from a fixed seed, core against specification.
6. Its instruction count beside the same operation written directly in Rust.

## Step 1. Rules, documents and statements

| Row | Work | Done when |
|---|---|---|
| 1.1 | `CLAUDE.md`, threat model, platform contract, service table, decisions, this plan | the maintainer has reviewed them |
| 1.2 | The promises, as Lean statements that compile; the audit; a planted fault for each gate | `scripts/check.sh` passes and each fault is caught |

## Step 2. Startup, and the device tree reader as the pilot

| Row | Work | Done when |
|---|---|---|
| 2.1 | The Rust workspace, the gates for dependencies, `unsafe` and allocation, and the test runner under QEMU | each gate catches its planted fault |
| 2.2 | How a core is built and linked: standing alone, the audit of its compiled form, the shared loop function (D7) | a planted allocation, constant and free recursion are refused |
| 2.3 | The image header, relocation to the load address, the stack, and the debug console | one image prints from three different bases |
| 2.4 | The exception vectors, and a report of any fault on the console | a planted fault is reported, not silent |
| 2.5 | **Pilot core:** the device tree reader | `DeviceTree.Promise` and `Core.Promise` are kept |
| 2.6 | Measure the pilot: instructions, size, proof effort | the numbers are in [`MEASUREMENTS.md`](../docs/MEASUREMENTS.md). If the method costs too much, the maintainer hears it before another core is written |
| 2.7 | Page tables: RAM one-to-one with 4 KiB granules (D16), the firmware's pages never writable and executable, caches on | a test reads the tables back; a write to code and a jump to data both fault |

## Step 3. Memory

| Row | Work | Done when |
|---|---|---|
| 3.1 | The memory map core, with a fixed number of entries, behind a small interface that Cada's allocator can later fill | `MemoryMap.Promise` is kept |
| 3.2 | `AllocatePages`, `FreePages`, `GetMemoryMap`, `AllocatePool`, `FreePool` | random call sequences agree with the specification |
| 3.3 | The memory side of `ExitBootServices` | a stale key changes nothing, in the test too |

The services of 3.2 and 3.3 are safe Rust functions. The functions that a program can call,
which take pointers, came with the boot services table in row 4.4.

## Step 4. Handles, events and programs

| Row | Work | Done when |
|---|---|---|
| 4.1 | The handle and protocol table core. Handles carry a generation, as Cada's pool does | `Handles.Promise` is kept |
| 4.2 | The generic timer and the GIC; events, timers, priority levels, `Stall` and the watchdog, all waiting with `WFI` | a notification function that calls back into the firmware works at each level |
| 4.3 | The program loader core | `Loader.Promise` is kept |
| 4.4 | `LoadImage` from memory, `StartImage`, `Exit`, `UnloadImage`; FP and SIMD on; caches cleaned after loading; page permissions by D8 | our own test program starts, calls every service so far with good and bad arguments, and exits |
| 4.5 | The list of what is checked of each pointer a program passes, call by call, in `SERVICES.md` | review |
| 4.6 | The page mapping core, which the maintainer asked for before step 5. It replaces the tested Rust of row 2.7 that chose what to map, and with which rights | `Mapping.Promise` is kept |

## Step 5. Virtio

| Row | Work | Done when |
|---|---|---|
| 5.1 | The queue core, driver side | `Virtqueue.Promise` is kept |
| 5.2 | Finding devices, agreeing features, setting up queues in the restricted pool, time limits and reset. What a device states is judged by a small core of its own (D33) | works with and without a pool in the device tree; every address written lies in the pool |
| 5.3 | Block, with several requests in flight; block I/O protocol | reads agree with the disk's file |
| 5.4 | Console, output batched; text input and output protocols; device paths | a session by script |
| 5.5 | Entropy; the random number protocol | bytes arrive |
| 5.6 | A hostile device that rewrites queue memory between reads | a planted double read is caught |

## Step 6. Disks and files

| Row | Work | Done when |
|---|---|---|
| 6.1 | The GPT and MBR core. CRC-32 comes from a core here that Lean-gz replaces once it is on this version of Lean (D39) | `Partition.Promise` is kept |
| 6.2 | The FAT core: volume, chains, directories; and a core of its own for long and short names | `Fat.FilePromise` and `Fat.DirectoryPromise` are kept |
| 6.3 | The file protocol, large reads, a sector cache of fixed size, collation; `LoadImage` from a device path | our test program loads from FAT12, FAT16 and FAT32 |

## Step 7. Boot manager, variables and runtime

| Row | Work | Done when |
|---|---|---|
| 7.1 | The variable store core and the boot order core, and small ones for load options and the clock's dates | `Variables.Promise`, `BootOrder.Promise` and `LoadOption.Promise` are kept |
| 7.2 | The boot manager: load options, short device paths, the fallback program | each path is tested, and each way to fail |
| 7.3 | The runtime part, 64 KiB-aligned, with no absolute pointers; `SetVirtualAddressMap`, reset, the clock, the property tables | it works at new addresses, with boot memory overwritten first |
| 7.4 | The HII database and string protocols | EBBR's list is complete but for the known gaps |
| 7.5 | A Linux kernel through its EFI stub | it reaches user space, and reads variables at run time |
| 7.6 | A core that reads the packages of the HII database, in place of the reader in Rust (D55) | `Hii.Promise` is kept |

## Step 8. The distributions, and the first hand-back

| Row | Work | Done when |
|---|---|---|
| 8.1 | Debian, Ubuntu and Fedora, pinned by URL and SHA-256, in CI if they fit and otherwise nightly | a login prompt on each |
| 8.2 | Every parser against corrupted input, end to end | no fault, no endless run |
| 8.3 | Measurements: instructions and device register accesses to the start of the boot loader and to `ExitBootServices`; image size; RAM use | recorded, and budgets proposed. They become gates once the maintainer agrees |
| 8.4 | Hand-back to Odo | the list below is complete |
| 8.5 | A window for DMA and the tree's reservation block, as Odo's D27 needs them | the three distributions start on a machine whose devices refuse every other address, with interrupts by level |

**The hand-back** is [`docs/HANDBACK.md`](../docs/HANDBACK.md): one commit to pin; a reproducible build of one image file and its SHA-256;
the platform contract with the smallest RAM; the service table; the exact theorem names; the
measurements; and everything trusted or unproved, with each Rust module that handles raw
pointers.

## Step 9. A design for Secure Boot and persistent variables

A document for the maintainer: what each protects, the signature code it needs, how that
code would be proved, and where keys and variables would live. It is
[`SECURE_BOOT_AND_VARIABLES.md`](SECURE_BOOT_AND_VARIABLES.md). The maintainer made its
choices on 26 December 2026, and steps 10 and 11 follow from them.

## Step 10. Secure Boot

Each core comes with its proof.

| Row | Work | Done when |
|---|---|---|
| 10.1 | Small blocks of memory no longer take an entry of the map each. Cada's region heap finds room for them (D70). Done in version 0.11.0 | the three images hold no more than half of the map with Secure Boot on |
| 10.2 | SHA-256, from Odo (D63, D71), for a message in pieces. The firmware does not use it before row 10.4. Done in version 0.11.1 | its promise is kept, and its cost is measured |
| 10.3 | What is hashed, the decision for the image's list, and the loader's new promise (D72). The firmware does not use them before row 10.4. Done in version 0.11.2 | the promises are kept |
| 10.4 | The page in the image, the script that fills it in, the check in `LoadImage`, the variables (D73). Done in version 0.12.0 | the three images start with Secure Boot on; changed programs are refused; a planted fault that skips the check is caught |
| 10.5 | SLH-DSA's verification, and the script that makes keys and signs (D74). The firmware does not use them before row 10.6. Done in version 0.12.1 | the promise is kept; NIST's published test vectors agree |
| 10.6 | The signed list, and the promise about the whole decision (D75). Done in version 0.13.0 | a new shim starts after a list for it is signed, with the same image; a list that is changed, too old or signed by another key is refused |
| 10.7 | SHA-256 moves to a repository of its own, which this project and Odo both pin. The maintainer agreed on 28 December 2026. The repository is Lean-sha256. Done here in version 0.14.1 (D79); Odo's part is a pull request there | neither project holds a copy, and the promises here are kept with nothing changed in their statements |
| 10.8 | The specifications of SHA-256 and of SLH-DSA's verification are proved equal to those of VCVio, a library that others wrote and that [Assay](https://github.com/swva-technologies/assay) uses. The proof goes into [assay-bridge](https://github.com/swva-technologies/assay-bridge), which then imports this project, so nothing here gets a new dependency. Both have to be on one version of Lean first. The maintainer agreed on 28 December 2026 | both equalities are theorems there, and VCVio's bound on forging a signature is stated for the specification here, with its assumption that SHA-256 is a random oracle |
| 10.9 | SHA-256 works on a block in one step, with the function that Lean-sha256 0.3.0 has for it. The maintainer asked for it on 28 December 2026. It needs row 10.7 only. Done in version 0.15.1 (D80) | the promises are kept with nothing changed in their statements, and a start with Secure Boot is measured again |

## Step 11. Persistent variables

It needs nothing from step 10. Odo has to provide the disk, a pool of its own for it and the reserved mark before a guest there can use
it, and has no row for them yet. Section 11 of the [contract](../docs/PLATFORM_CONTRACT.md) says exactly what is needed. QEMU is enough to build and test it.

| Row | Work | Done when |
|---|---|---|
| 11.1 | The format of the disk, with its two copies, and the platform contract for it (D76). The firmware does not use the disk before row 11.2. Done in version 0.13.1 | the promises are kept, and Odo has the final contract. Row 11.3 does not start before that |
| 11.2 | Finding the disk, loading at the start, and saving before the system runs (D77). Done in version 0.14.0 | `BootNext` works once; a power cut at any write leaves a guest that boots; a disk with other data on it is left alone; a disk whose node names a window or no pool, or shares its pool, is not used (D68) |
| 11.3 | Saving at run time, with the store's changed promise (D78). Done in version 0.15.0 | the three distributions change the boot order and it holds after a restart; a device that does not answer costs a caller no more than the time limit; hibernation loses no data; the runtime part gives the disk no address outside of its own pool |

## Conditions the promises carry

The brief's table of proofs was turned into statements. None looked false. These are the
places where the exact statement says something the brief did not spell out.

1. **Work bounded "by sizes the firmware chose".** A FAT chain's length is chosen by the
   disk. The bound still holds, through the format's limits: a file is under 4 GiB, and a
   directory is at most 2 MiB. So a walk follows fewer than 2^23 links, a fixed number but a
   large one. Each single call of a core is small.
2. **A core's work may depend on the size of a buffer it is handed,** such as a program's
   file. It never depends on what the buffer holds.
3. **"Changes nothing" in `ExitBootServices`** is about the call. UEFI lets a program's own
   functions run during it, and they can allocate.
4. **Keys never repeat** only if the counter never wraps, so the memory services refuse
   changes after 2^64 − 1 of them.
5. **RAM means whole 4 KiB pages.** A part of a page at the edge of RAM is dropped.
6. **The 64 KiB rule is promised in a stronger form.** Runtime code and data never share a
   64 KiB frame with anything else, so an operating system with 64 KiB pages can give them
   different permissions.
7. **Permissions are per page.** A program whose code and writable data share a page is
   refused, even if its sections are declared properly.
8. **"Reads return the last write"** ends at `ExitBootServices` for variables that are not
   marked for run time. UEFI hides them.
9. **Choosing what to boot always ends.** The program that is chosen may not.
10. **Partitions inside an MBR extended partition are not listed.** The extended one holds
    them, so listing both would break the rule that partitions do not overlap.
11. **The Rust loop that feeds a core** disk blocks or device answers is not proved. Where a
    promise speaks of a whole read, the Lean model covers the sequence of calls, and review
    and tests hold the Rust loop to it.
12. **All the promises about memory can hold together.** They were tightened in step 1 without
    a model that kept them. Now the specification is proved to keep every one, so none is false
    or too strong.
13. **No property's value leaves the device tree reader** (D14), so the promise about those
    ranges holds without saying anything. What the reader decodes from them is held to the
    specification by `Core.Promise.equal`.
14. **The promises about page tables assume two things of the caller**: that it stores the entry
    which names a new table after every call, and that it stops if a call that told RAM was
    refused, as the firmware does. `docs/THREAT_MODEL.md` lists what else is outside them.
15. **All RAM the tables were told of counts, not only what is mapped.** A device is refused if
    any byte of its pages is in such a range, in RAM that nobody may map or in a part of a page
    too.

16. **The promises about FAT are about one read, and the table it reads.** `Core.Fat.reading_kept` holds
    whatever was read before, and `Core.Fat.resuming_did` for a read that goes on where an earlier one
    ended. A disk that says something else at the second read is still read inside its partition.
17. **What the boot manager reads is copied first.** `BootNext` and `BootOrder` are read once, so the
    order cannot change while it is followed, and the promise that choosing ends holds for whatever a
    program that comes back has written.

## Risks

| Risk | Answer |
|---|---|
| Proof effort for six parsers | the pilot took about 2,900 lines of proof for 365 of core, the memory map 4,500 for 329, the program loader 1,600 for 160, the page tables 5,000 for 398, and partitions, FAT and names 4,900 for 554, and variables, the boot order, load options and dates 3,400 for 383 ([`MEASUREMENTS.md`](../docs/MEASUREMENTS.md)). None is left |
| A distribution's boot loader breaks a rule on memory permissions | D8. The three pinned images hold no such program. Another release can, and is then reported to the maintainer |
| A pinned image goes away from its host | the test then fails and says so. Another image is pinned in its place |
| An update of a kernel turns restricted pools on or off, and the guest stops at its next start, since Odo gives it only one of pool and window | Odo's to answer, in the guest's manifest. The firmware starts with either |
| QEMU does not model caches, so the maintenance at startup and after loading a program is untested | review now; run on Odo or on a Raspberry Pi 5 under another hypervisor as soon as one can |
| Odo's board differs from QEMU | the contract's sections 8 and 9; run on Odo as soon as it can start a guest |
| A boot loader keeps so many large blocks of the pool, or of rare kinds, that the map is full, since each is an entry (D19) | small ones share regions since version 0.11.0 (D70). With Secure Boot on, which only a prototype did, the three distributions reach 45 of 1,024 entries |
| `reserve-x18` is an option that Rust 1.94.1 warns about and a later Rust may refuse (D52) | the toolchain is pinned, and `check_image.py` reads the machine code. A newer Rust needs another way to say it |
| A distribution's boot loader needs a service EBBR leaves out | none of the three does |

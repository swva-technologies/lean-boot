<!-- SPDX-License-Identifier: MIT -->
# Hand-back to Odo

What Odo needs to use version 0.15.2, and everything that it takes on trust.

## The commit to pin, and the image

Pin the merge commit of the pull request that brought version 0.15.1. A file cannot name the commit
that holds it, so [`PLAN.md`](../planning/PLAN.md) names it from the next change on.

One command builds the one file that Odo loads, and compares it with a build in a directory of
another name and with the SHA-256 in [`image.sha256`](../image.sha256):

```sh
scripts/setup_lean.sh
python3 scripts/reproduce.py
```

The file is `rust/target/firmware/aarch64-unknown-none-softfloat/release/lean-boot.img`. The toolchains
are pinned: Lean 4.37.1 by its SHA-256, and Rust 1.94.1 by its version. CI runs the same comparison on
another machine for every pull request. Both are x86-64 Linux, and no other kind of host was tried.

**Secure Boot** needs one more step, for each guest or for all that start the same programs. This makes an image that starts only the
programs that are named, and prints the SHA-256 of the new file, which is the one to put into Odo's manifest:

```sh
python3 scripts/secure_boot.py image lean-boot.img guest.img BOOTAA64.EFI
```

A program is a file, or its hash as the firmware prints it when it refuses one. For a distribution, its shim is enough: the file
`\EFI\BOOT\BOOTAA64.EFI` of its disk. If shim has a boot option of its own, it is usually the same program under another name. The page holds 83 hashes. Without this step every program starts.

**A new shim needs no new image if this one has the owner's public key.** Then a file on the guest's disk can allow more programs, once the owner has signed it. The
private key stays on the owner's machine:

```sh
python3 scripts/slh_dsa.py key private.key public.key
python3 scripts/secure_boot.py image --key public.key --lowest 1 lean-boot.img guest.img BOOTAA64.EFI
python3 scripts/secure_boot.py list private.key 1 ALLOWED.DB old/BOOTAA64.EFI new/BOOTAA64.EFI
```

Put the signed list on the guest's disk as `\EFI\LEANBOOT\ALLOWED.DB`, on its EFI partition, before the new shim. Only the first file system that has the file
counts. Give each list a higher number than the one before. **An old list stays good until a new image has a higher lowest number,** so that is how a program is
withdrawn for certain. A list is good for every guest whose image has the same key.

A UEFI program starts from a disk, never from this file. Odo loads the image as it loads a Linux
kernel, with a device tree. [`PLATFORM_CONTRACT.md`](PLATFORM_CONTRACT.md) is all that it has to provide:
section 6 has the smallest RAM, and section 9 the places where Odo's specifications were silent.

## What boots

Unmodified images, pinned by URL and SHA-256 in [`distributions.py`](../scripts/distributions.py),
from the firmware's first instruction to a login prompt on QEMU's `virt` board:

| Image | Programs it starts |
|---|---|
| Debian 13, cloud image `generic` of 17 December 2026 | shim, GRUB, Linux |
| Ubuntu 24.04, minimal cloud image of 11 December 2026 | shim, GRUB, Linux |
| Fedora 45, cloud image 1.4 | shim, GRUB, Linux |

CI boots all three for every pull request. A kernel of Ubuntu also starts by its own EFI stub, without
shim and GRUB, in `scripts/test_firmware.py`.

CI also boots all three on a machine that confines devices as Odo plans to. They offer `ACCESS_PLATFORM`, interrupt
by level, and refuse every address outside of one range: a window of 70 MiB for Debian and Fedora, whose kernels do not support
restricted pools, and a pool of 64 MiB for Ubuntu. No access was refused. There the firmware has Secure Boot on, and one image that allows nothing by itself starts all three, each after a list for its shim was signed. Linux says that Secure Boot is on. By hand, they also started with four
virtio slots and no PL011. **Nothing has run on Odo or on real hardware yet.**

No program in them was refused for a section that is both writable and executable.

**Variables over a restart** need a small disk of their own, by section 11 of the contract. Since version 0.15.0 the firmware saves to it while
the operating system runs, too, for tools such as `efibootmgr` and for installers. Debian, Ubuntu and Fedora each made a boot option in the way of `efibootmgr`, put it first, and were started by it after a restart. Without the disk nothing changes.
Each save starts the device and resets it again, about 40 accesses of its registers.

## Services

[`SERVICES.md`](SERVICES.md) lists every UEFI service and protocol, whether it is there, what is checked
of its pointers, and the two known gaps against EBBR: optical images, and the network protocol.

## Theorems

[`Promises/Theorems.lean`](../lean/LeanBoot/Promises/Theorems.lean) has one theorem for each list of promises. All are in the
namespace `LeanBootAudit`, and what they say is in
[`Promises/Spec.lean`](../lean/LeanBoot/Promises/Spec.lean) and can be read without a proof. They use no axiom but `propext`,
`Classical.choice` and `Quot.sound`, which the audit checks at every build. None of the promises was
found false or too strong, and none is open.

What the firmware may rely on, one theorem for each subject:

| Subject | Theorem |
|---|---|
| Device tree | `tree_reader_safe` |
| Memory map, small blocks included | `memory_services_safe` |
| Handles and protocols | `handles_safe` |
| Loading a program | `loader_safe` |
| What is hashed of a program, and which hashes a list allows | `secure_boot_safe` |
| Whether a program may start, by the list in the image and the signed one | `decision_safe` |
| Page tables | `mapping_safe` |
| The virtio queue | `queue_safe` |
| What a device states | `devices_safe` |
| Partition tables | `partitions_safe` |
| Files and directories of FAT | `files_safe`, `directories_safe` |
| Variables | `variables_safe` |
| Variables on a disk of their own | `saved_variables_safe`, `saved_variables_all_safe` |
| What to boot | `boot_order_safe` |
| Load options | `load_option_safe` |
| HII packages | `packages_safe` |

That each linked call answers what its specification says, in a limited number of rounds:

`tree_reader_core`, `tree_size_core`, `memory_setup_core`, `memory_calls_core`, `memory_entry_core`, `small_blocks_core`,
`handles_start_core`, `handles_calls_core`, `loader_open_core`, `loader_next_core`,
`mapping_start_core`, `mapping_calls_core`, `queue_start_core`, `queue_calls_core`, `devices_core`,
`crc32_core`, `sha256_start_core`, `sha256_update_core`, `sha256_finish_core`, `authenticode_core`, `hash_list_core`, `signature_core`, `signed_list_core`, `gpt_size_core`, `gpt_header_core`, `gpt_entries_core`, `mbr_core`, `fat_open_core`,
`fat_follow_core`, `names_next_core`, `names_same_core`, `variables_start_core`,
`variables_calls_core`, `saved_kind_core`, `saved_stamp_core`, `saved_check_core`, `saved_newer_core`, `saved_next_core`, `boot_attempt_core`, `load_option_core`, `clock_date_core`,
`clock_count_core`, `packages_core`, `packages_string_core`.

[`PLAN.md`](../planning/PLAN.md), "Conditions the promises carry", lists where a statement says something
that the brief for this project did not spell out.

## Measurements

[`MEASUREMENTS.md`](MEASUREMENTS.md) has them all. The starts of the three distributions, the size of the
image and its memory are under "version 0.9.0", and what changed since is under later versions. What Secure Boot costs is under "version 0.12.0", and with a signed list under "version 0.13.0". Its budgets are gates (D61).

## What is trusted, or not proved

None of this may become an assumption of Odo's isolation theorem. A fault here costs the guest it
runs in. [`THREAT_MODEL.md`](THREAT_MODEL.md) says more about each point.

- Lean's kernel and the three axioms above.
- Cada, at the commit that `lakefile.toml` names: that its linked heap does what its specification says is proved there, and
  `Core.SmallBlocks.gives`, `takes_back` and `started` say it for the regions here.
- Nothing more for Lean-sha256, at the commit that `lakefile.toml` names. Its functions are compiled into the core here, and the build
  checks its proofs with those of this project.
- Lean's compiler to C, the C compiler and the linker of its toolchain, and Rust 1.94.1.
- The two loads and the store that connect a core to memory, three lines of C. CI holds each to its one instruction (D81).
- That nobody finds two messages with one SHA-256 hash, and that nobody signs a list without the private key.
- The processor, the interrupt controller and the timer, and that Odo builds the machine that the contract
  describes.
- That the specifications say what UEFI, FAT, virtio and the device tree standard mean.
- Every program after the firmware. It has the same privilege. Without Secure Boot nothing says which programs these are. With it, the lists do, and what they start in turn is theirs to check.
- All Rust and assembly of the firmware. That covers the order in which cores are called, that their answers
  are carried out, and the decisions that Rust still takes on data from outside, which the threat
  model lists file by file.
- **What was not tested.** QEMU models no caches, so the cache maintenance is held by review alone. The emulated Raspberry Pi 5 last ran
  version 0.6.0.

### Rust that handles raw pointers

Only these files may use `unsafe`. [`check_unsafe.py`](../scripts/check_unsafe.py) lists them with the number
of uses, reads the compiler's own output, and fails if either changes.

| File in `rust/` | What it does |
|---|---|
| `lean-boot/src/start.rs` | the first instructions, relocation, the stack, the exception vectors, power-off |
| `lean-boot/src/pages.rs` | turns the page tables on and changes them |
| `lean-boot/src/registers.rs` | registers of the console, the interrupt controller, the clock and virtio devices |
| `lean-boot/src/shared.rs` | memory shared with a device |
| `lean-boot/src/processor.rs` | the interrupt mask, the counter, caches and sleep |
| `lean-boot/src/calls.rs` | calls into programs, and the ways back |
| `lean-boot/src/pointers.rs` | every pointer that a program passes, and the memory that the firmware keeps for the runtime part and the disk for variables |
| `lean-boot/src/state.rs` | the one shared state |
| `lean-boot-runtime/src/part.rs` | the runtime services, whose callers are trusted with their pointers |
| `lean-boot-runtime/src/part/device.rs` | registers and shared memory of the disk for variables, while the operating system runs |

The twenty-three faces of the cores declare the linked functions and call them. They pass pointers to words that
Rust owns, or to bytes that it borrowed: `lean-boot-authenticode`, `-blocks`, `-clock`, `-crc32`, `-device`, `-fat`, `-handles`, `-hash-list`, `-loader`,
`-mapping`, `-memory`, `-names`, `-option`, `-order`, `-packages`, `-partition`, `-queue`, `-saved`, `-sha256`, `-signature`,
`-signed-list`, `-tree` and `-variables`. In each it is `src/lib.rs` and the declarations that the build writes; in `-device` it is
`src/calls.rs`. The faces of the two cores of Cada that are linked, `cada-heap` and `cada-tree`, do the same.

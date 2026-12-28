<!-- SPDX-License-Identifier: MIT -->
# Platform contract

What the firmware needs from the machine it runs on, and what it promises in return.
Odo's virtual board is the target. QEMU `virt` stands in for it until Odo can run a guest.
Anything not written here is not relied on.

Odo's side was read at commit `f5cd7d2` (version 0.1.8), and for windows and the gaps in section 9 again at `661444f`
(version 0.1.43). seLe4n's hypervisor plan was read at `45e4252`. Sections 9 and 10 list where they are silent or disagree, and section 11 is about a disk that is not used yet.

## 1. The image

One file, with the 64-byte header of an arm64 Linux `Image`, loaded as Linux's boot
protocol says ([Booting AArch64 Linux](https://docs.kernel.org/arch/arm64/booting.html)).

| Field | Offset | Value |
|---|---|---|
| `code0`, `code1` | 0, 4 | a branch to the start |
| `text_offset` | 8 | 0 |
| `image_size` | 16 | the whole footprint, zeroed data and first stack included |
| `flags` | 24 | little-endian; 4 KiB pages; may be placed at any 2 MiB-aligned base |
| `res2` to `res4` | 32 | 0 |
| `magic` | 56 | `ARM\x64` |
| `res5` | 60 | 0: this is not itself a UEFI program |

The loader must leave `image_size` bytes from the base free, not only the file's length.
The image runs at any 2 MiB-aligned base in RAM and relocates itself.

For Secure Boot, the owner of the guest fills in one page of the file before Odo gets it (D73, D75). Odo sees another file with another hash, and nothing else changes.

## 2. State at entry

| Item | Required |
|---|---|
| Exception level | EL1, AArch64, little-endian. There is no EL2 to use |
| `x0` | the physical address of the device tree; `x1` to `x3` are 0 |
| MMU | off |
| Interrupts | debug, SError, IRQ and FIQ all masked |
| Caches | the image, all `image_size` bytes of it, and the device tree are cleaned to the point of coherency, since the first reads bypass the data cache; no stale instruction cache lines for the image |
| `CNTFRQ_EL0` | the counter's frequency |
| Processors | one is on. The rest are off until the operating system calls PSCI `CPU_ON` |
| Devices | every virtio device is reset; no DMA is in progress |

Until the MMU is on, the firmware makes only aligned accesses.

## 3. The device tree

A flattened tree of version 17 or later, at an 8-byte-aligned address, at most 2 MiB, inside
RAM and outside the image. It is the only description of the machine.

The firmware reads the children of the root and of `/reserved-memory`, and takes at most 256
ranges and devices from them. A device deeper in the tree is ignored. A tree that is not in
the format, or a node it would use with a property that makes no sense, stops the start.

| Node | Used for | Needed |
|---|---|---|
| `/memory` | all RAM. Several nodes or ranges are allowed, but if two overlap, the start stops. Partial pages are dropped. No page of a device may hold a byte of RAM | yes |
| `/reserved-memory`, and the tree's reservation block | ranges never handed out, as the text below says | if present |
| `restricted-dma-pool` in `/reserved-memory`, named by a device's `memory-region` | where that device's queues and buffers go | Odo by default |
| a child of the root with `dma-ranges` and a `phandle`, named by a device's `interconnects` | a **window**: where the queues and buffers of a device without a `memory-region` go | Odo, for a kernel that does not support pools |
| `/psci`, `method` | `hvc` or `smc` | yes, 1.0 or later |
| `arm,armv8-timer` | the virtual timer's interrupt (third entry) | yes |
| `arm,cortex-a15-gic` or `arm,gic-400` | distributor and CPU interface | yes |
| `virtio,mmio` | registers, one interrupt and its trigger type. Up to four disks, one console and one source of entropy are used, the first of each in the tree's order | no; without a disk there will be nothing to boot |
| `/chosen`, `stdout-path` | nothing: the firmware does not read it. EBBR requires it for the operating system | see gap G5 |
| `arm,pl011` | debug console on QEMU: the first one, if there is one. The firmware never waits for it, so it must accept every byte at once, as QEMU's does | no |
| `arm,pl031` | the clock on QEMU: the first one, if there is one. It is read and set only for `GetTime` and `SetTime` | no |

Nodes whose `status` is neither absent, `okay` nor `ok` are ignored. The exception is a virtio device that is
`reserved`, which section 11 is about. Others are ignored too: the firmware touches no register that is not in this table.

**What the operating system gets** is a byte-for-byte copy of the tree, as a UEFI
configuration table in `EfiACPIReclaimMemory`. The firmware edits nothing.

**Where a device's memory goes** is decided for each device by its own node:

1. `memory-region` names a pool, and that is used.
2. Without it, the first entry of `interconnects` names a window, if `interconnect-names` begins with `dma-mem`.
   Without `interconnect-names` nothing is a window, as in Linux. A list of names that begins with another one stops the
   start.
3. Without either, ordinary RAM is used.

A device that names a pool or a window gets memory there or is not used. It never falls back to
ordinary RAM. The registers of a window's node, if it has any, are not touched, and its type is not looked at.

A window has to be at the same addresses for the devices as for the processor. A range of
`dma-ranges` that is not is passed over. If several are left, a device's area lies in one of them.

**Memory that is set aside.** Ranges in `/reserved-memory` marked `no-map` are `EfiReservedMemoryType`.
The others there, the pool among them, and **every range in the reservation block** are
`EfiBootServicesData` from the start to the end of boot services. The firmware gives no page of them out,
neither to itself nor to a program, which may ask for any page or for that one. So the operating system can use what the
reservation block named as soon as it runs, and learns of the rest from the device tree, as Linux expects.

There is **one exception**: the areas of section 5. They lie in a pool, or in a window that one entry of the
reservation block covers whole. Other reservations inside it are kept out of them, and so are the tree and the firmware.
A window that is not set aside like that is ordinary memory: programs get pages of it, and a device's area
is allocated there like any other.

## 4. Processor, interrupts and time

- Addresses are at most 39 bits, Odo's limit. RAM is mapped one-to-one with 4 KiB
  granules, in the largest entries that fit. A range marked `no-map` is not mapped, and
  neither is a page that is only partly RAM.
- The virtual counter and timer only. Odo emulates the physical ones, at one exit an
  access.
- GICv2: every interrupt in group 0, enabled by `GICD_CTLR` and `GICC_CTLR` bit 0. The
  firmware enables only the interrupts it uses, sets their triggers as the device tree says, and
  disables them again in `ExitBootServices`. The distributor's registers up to `0xcff` have to be
  there. Without a GICv2 and the virtual timer's own interrupt, the start stops.
- `WFI` wakes on an enabled pending interrupt even while the processor masks it.
- PSCI calls used: `PSCI_VERSION`, `SYSTEM_OFF`, `SYSTEM_RESET`. A warm reset is a cold one.
- Identification registers are read once, at start. Cache maintenance is by address, never
  by set and way, which Odo ignores.

## 5. Virtio

Virtio 1.2 over MMIO, register version 2. A device with version 1 is ignored.

| Topic | The firmware |
|---|---|
| Registers | aligned 32-bit loads and stores of one register, without write-back, so that a trapped access can be decoded |
| Configuration space | read at each field's own width, and again if `ConfigGeneration` moved |
| Features taken | `VERSION_1`, always; `ACCESS_PLATFORM` if offered; for block, `RO`, `BLK_SIZE`, `FLUSH`, `SIZE_MAX`; for console, none; for entropy, none. `SEG_MAX` is not needed: a request has one buffer of data |
| Features never taken | `INDIRECT_DESC`, `EVENT_IDX`, `RING_PACKED`, `NOTIFICATION_DATA`, multiport |
| Queues | split; a power of two no larger than `QueueNumMax`, and at most 64; at least 4 entries are needed, since a block request takes 3 |
| Used lengths | must be exact. A read that says it wrote less than its buffers hold has failed, since the rest may be old |
| Refusals | reads `FEATURES_OK` and `QueueReady` back, and gives up on a device that did not keep them |
| Interrupts | needed: a device whose interrupt does not work is not used. Both bits are acknowledged without reading `InterruptStatus`, which saves an exit, and the queues are looked at after that. Works with level and edge triggers |
| Time limit | after 10 seconds without any progress the device is reset and an error reported. After 1 second the console's text is given up |
| End | resets every device in `ExitBootServices` and waits until its status reads 0. Afterwards only the disk of section 11 is used, and only for a save |

Every queue and buffer for a device with a pool or a window lies in it, and data is copied in
and out. A program's own memory is never named to a device. Pool and window are mapped as normal write-back, inner-shareable memory. The firmware
takes areas of whole pages there, around whatever else is reserved:

| Device | Area |
|---|---|
| Disk | 65 pages: its queue, and four buffers of 64 KiB |
| Console | 3 pages |
| Entropy | 1 page |

**The smallest pool or window** for one of each is 69 pages, 276 KiB, and 65 pages more for each further disk.
A device that finds no room is not used.

Disks are raw, with 512-byte or 4,096-byte blocks. They are read at the start, to find the
partitions and the FAT volumes, and again after a program has written to them (D47). The sectors of a volume have to be as large as the blocks.

## 6. Smallest RAM

**The firmware needs 8 MiB.** That is `image_size` (1,704 KiB), 256 KiB for each region of small blocks, 192 KiB for the part that stays for the
operating system, 516 KiB while it looks for partitions, 276 KiB for each disk, the console
and the entropy device together, and a device tree of at most 2 MiB twice, with its copy. With QEMU's
tree of 1 MiB and a small program on one disk, it starts with 5 MiB.

**A guest needs what its boot loader and operating system need,** which is much more. Tried on QEMU with
two processors, to a login prompt:

| | Reaches it with | Does not with |
|---|---|---|
| Ubuntu 24.04, minimal | 192 MiB | 160 MiB, where GRUB says "cannot load image" |
| Debian 13 | 256 MiB | 192 MiB, where Linux finds no memory for its initial file system |
| Fedora 45 | 384 MiB | 256 MiB, where Linux starts but shows no prompt within 170 seconds |

A restricted pool comes on top, since the operating system uses it for nothing else. A window is a part of the
RAM.
**Recommended: 512 MiB, and the pool.**

## 7. What the firmware promises Odo

- It uses only the devices in the device tree, and makes no hypervisor call but PSCI.
- It gives a device no address outside of the pool or window that the device's node names.
- After `ExitBootServices` it touches no device. Its runtime code makes PSCI calls and
  reads its own memory. It leaves the register x18 alone (D52).
- With nothing to boot it says so on the console and calls `SYSTEM_OFF`. After a fault of its
  own it reports the registers on the debug console and does the same. If the device tree
  cannot be read, it does not know how to call PSCI, and waits for ever with `WFI`.

## 8. QEMU stands in

```text
qemu-system-aarch64 -M virt,gic-version=2 -cpu cortex-a76 -m 1G -nographic \
  -global virtio-mmio.force-legacy=false -kernel lean-boot.img \
  -drive if=none,file=disk.img,format=raw,id=d -device virtio-blk-device,drive=d
```

This differs from Odo's board, by QEMU 8.2.2's own device tree:

| | QEMU `virt` | Odo |
|---|---|---|
| Virtio interrupts | edge-triggered | level-triggered |
| Empty virtio slots | 32 slots; an empty one has device number 0 | not specified |
| Pool or window | none | one of them, by default |
| Console | PL011, named by `stdout-path` | virtio console |
| Clock | PL031 | planned; type not specified |
| Other devices | flash, PCIe, GPIO and more, which the firmware ignores | none |

**A machine that refuses.** QEMU's devices can reach all of RAM, so a buffer at a wrong place does no harm there.
`scripts/refusing_qemu.py` builds QEMU 8.2.2 with a few lines more. Its virtio devices reach one range,
and an access elsewhere fails and is reported. `scripts/distributions.py --confined` starts all three distributions on it,
up to the login prompt, in every run of CI:

| | Debian 13 and Fedora 45 | Ubuntu 24.04 |
|---|---|---|
| What the devices reach | a window of 70 MiB at the start of RAM, in the reservation block | a restricted pool of 64 MiB there |
| Interrupts of virtio devices | level | level |
| `ACCESS_PLATFORM` | offered | offered |
| Linux's own contiguous memory (`linux,cma-default`) | outside the window | wherever Linux puts it |

Not one access was refused, neither the firmware's nor the kernel's. That each has its own kind is Odo's plan (its D27).
In a trial, Ubuntu's kernel put its bounce buffer outside of such a window and stopped at its disk. QEMU's lines for virtio are levels
already and only its device tree calls them edges, so the tests change the tree. With the tree
that names neither pool nor window, the same devices refuse, which shows that the machine tests something.

`scripts/test_firmware.py` also asks QEMU for each address that the devices were given, in a pool, in a window of
either kind, and in a pool that lies in a window. The disk that lies (`scripts/hostile_disk.py`) checks each
one in its queue.

All three distributions were also started by hand with four virtio slots and no PL011, where they came to a login prompt on the virtio
console.

## 9. Where Odo's specifications were silent or disagreed

Odo has a planned answer for each point now, in its
[guest firmware plan](https://github.com/swva-technologies/odo/blob/main/docs/planning/ODO_GUEST_FIRMWARE_PLAN.md), read at `661444f`.
**None is built yet.** The numbers stay, since Odo's documents use them. G1 to G4 matter to Odo's own Linux guests, with or without this
firmware.

| # | What was open | Odo's planned answer | What it means here |
|---|---|---|---|
| G1 | No device offered `VIRTIO_F_ACCESS_PLATFORM`, without which Linux ignores the pool | offered and required on every confined device | the firmware takes it if offered |
| G2 | A queue outside the pool was accepted | `QueueReady` reads back as 0 | the firmware reads it back, and gives up on the device |
| G3 | How a backend maps the pool, `dma-coherent`, and cleaning the image | write-back, inner-shareable mappings; `dma-coherent` on every virtio node; the loader cleans image and tree. The cleaning needs a call that seLe4n does not have yet | sections 2 and 5 stand |
| G4 | Status read 0 before the backend had let go | the guest's write is held until it has, because Linux does not read the status back after a reset. If a time limit ends first, the status reads `DEVICE_NEEDS_RESET` | the firmware waits for 0, and gives the device up without it |
| G5 | What `/chosen/stdout-path` names | the virtio console | nothing: the firmware does not read it |
| G6 | The clock's type | a PL031 | the driver is there |
| G7 | Block and console features, queue limits, empty slots | block offers `SIZE_MAX`, `SEG_MAX`, `BLK_SIZE` and `FLUSH`, console `SIZE`; at least 64 entries a queue; no node for an empty slot | fits section 5 |
| G8 | How large the pool is | a field of the guest's manifest, 64 MiB by default. A window has 68 to 70 MiB | far more than the 276 KiB of section 5 |
| G9 | A restart clears all guest memory, and UEFI variables with it | accepted. Keeping them would be a device of its own; Odo has no row for it yet | the firmware keeps them on a disk by section 11, if the guest has one |
| G10 | The state at entry | will be specified as in section 2 | section 2 stands |
| G11 | An access to an unclaimed address | the manifest's policy | the firmware makes none |

The disk for variables of G9 is described in section 11.

## 10. Where Odo and the brief for this project differ

- The brief says that every device register access costs a trip to the monitor. Under Odo's
  D11, a write to `QueueNotify` stops in the kernel and does not reach the monitor. Both are
  counted separately in the measurements.
- Odo's devices follow Virtio 1.2 and the brief says version 1. They mean the same: the
  feature `VERSION_1` and register version 2.

## 11. The disk for variables

This section is what a guest needs to keep its UEFI variables over a restart. What Odo has to provide is final since version 0.13.1
(row 11.1 of the [plan](../planning/PLAN.md)). **Since version 0.15.0 the firmware does all of it:** it reads the disk at the start, and saves to it both before and while the
operating system runs. A guest without the disk works as before: its variables are lost at a restart, and `SetVariable` fails while the operating system runs.

### The device and its node

| Item | Required |
|---|---|
| Device | a virtio block device of its own, as section 5 describes them, that can be written |
| Size | 1 MiB or more. Nothing past the first 1 MiB is used |
| Features | `VERSION_1` and `FLUSH`. A disk that offers `RO`, or no `FLUSH`, is not used. `ACCESS_PLATFORM`, `BLK_SIZE` and `SIZE_MAX` are taken if offered |
| Blocks | 512 or 4,096 bytes |
| Node | `virtio,mmio`, a child of the root, with `status = "reserved"`, by which the operating system leaves it alone, and `dma-coherent` like the others |
| `memory-region` | names one `restricted-dma-pool` in `/reserved-memory`, which no other node names |
| The pool | in RAM, at least 128 KiB, not marked `no-map`. It starts at a multiple of 64 KiB, and its size is one too |
| The registers | in a frame of 64 KiB that has nothing else in it which the operating system uses. Its other addresses can be empty, or have registers that only the firmware uses |

The firmware takes the first node in the tree's order that is reserved in this way and has a block device behind it. Its `memory-region` and `interconnects` have to make sense
like those of other devices, or the start stops. It needs no interrupt, and one that is there is not looked at. **If that one names a window, or no pool, or a pool that
another node names too, there are no lasting variables.** The firmware looks for such other nodes among the virtio devices, used and reserved, since it reads no other device's `memory-region`.
The debug console says why a disk is not used. The firmware never falls back to a window or to ordinary RAM. The same
holds in a guest whose other devices have a window: this disk still needs a pool.

The frames of 64 KiB are there because the operating system maps the pool and the registers for the runtime part, and its pages may be of that size.
Both are in UEFI's memory map as memory for run time: the pool as `EfiRuntimeServicesData`, the registers as `EfiMemoryMappedIO`.

### What the backend has to do

1. **Order and `FLUSH`.** The firmware has one request in the queue at a time. When a `FLUSH` is answered, everything that was
   answered before it is on the medium, also after a power cut or the end of the backend. The variables are only as safe as this is true.
2. **A block of 512 bytes is written whole or not at all.** That holds for the first block of the disk, which is written once in the
   disk's life. Whatever a cut leaves of any other write is found by a checksum.
3. **Work without an interrupt and without an exit.** The firmware sets `NO_INTERRUPT` in the queue, never enables the interrupt of this
   device, and looks for the answer in memory, while the guest's processor runs. So the backend has to get processor time
   while the guest spins, also if both share one processor.
4. **Work while the operating system runs.** `ExitBootServices` resets this device like the others. For each save after that the firmware sets it up from
   its reset, makes its requests and resets it again (D78). So all its registers have to work all the time, and a save is about 40 accesses of
   them, 5 of which write `QueueNotify`.
5. **Reset with the guest.** After a restart the device is reset, as section 2 says of all devices, and the disk holds what it held.
   The firmware makes the pool ready again by itself.
6. **Answer in time.** A save, with its write and its flush, has 5 seconds, and then it counts as failed. While the operating system
   runs, the firmware then uses the disk no more until the next start, and `SetVariable` fails.
7. **Give the disk to one guest.** Before each save at run time the firmware looks whether the disk is as it left it. If somebody else has saved there
   meanwhile, it writes nothing, and `SetVariable` fails until the next start.

**A guest that hibernates** can go on saving when it is back, also if another start of the guest has changed variables in between
(`scripts/test_firmware.py` tries it with Debian's kernel). Its disk, pool and registers have to be where they were.

### What is on the disk

Odo does not have to know it. It hands out a new disk with zeros, and may zero the first 1 MiB to forget a guest's variables. A disk that begins
neither with zeros up to 1 MiB nor with the mark is left alone: the firmware writes nothing to it.

| From byte | Size | What |
|---|---|---|
| 0 | 24 | the mark: `lean-boot values` in ASCII and the number 1, little-endian |
| 24 | 4,072 | zeros |
| 65,536 | up to 65,560 | the first copy |
| 589,824 | up to 65,560 | the second copy |

A copy is a list of 64-bit little-endian words: the CRC-32 of all that follows, the number of the copy, how many words the variables take,
and the variables. Each has five words, for its vendor (two), the bytes of its name, the bytes of its data and its attributes, and then the
name and the data, each filled up with zeros to a whole word. A copy is written in blocks of 4,096 bytes, with zeros after its end.
[`SavedVariables/Spec.lean`](../lean/LeanBoot/SavedVariables/Spec.lean) has the exact meaning.

**Nothing about security rests on it.** Whoever can write the disk can set any lasting variable, as the guest's own administrator can. They
cannot switch off Secure Boot or change its lists (D73). The checksum finds damage, and no forgery.

### What the firmware promises

- It gives the disk no address outside of the disk's pool, neither before nor after `ExitBootServices`.
- It writes nothing past the first 1 MiB, and nothing to a disk that is not its own.
- It saves only when a lasting variable was changed, and writes over the older copy. So each save is one write of at most 69,632 bytes, perhaps
  in several requests, and one flush. The first save on a new disk has one more write and flush, for the mark.

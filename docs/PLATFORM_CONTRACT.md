<!-- SPDX-License-Identifier: MIT -->
# Platform contract

What the firmware needs from the machine it runs on, and what it promises in return.
Odo's virtual board is the target. QEMU `virt` stands in for it until Odo can run a guest.
Anything not written here is not relied on.

Odo's side was read at commit `f5cd7d2` (version 0.1.8), and for the gaps in section 9 again at `1566c50`
(version 0.1.39). seLe4n's hypervisor plan was read at `45e4252`. The last two sections list where they are silent or disagree.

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
| `/reserved-memory`, and the tree's reservation block | ranges never handed out | if present |
| `restricted-dma-pool` in `/reserved-memory`, named by a device's `memory-region` | where that device's queues and buffers go. Without it, ordinary RAM is used | Odo by default |
| `/psci`, `method` | `hvc` or `smc` | yes, 1.0 or later |
| `arm,armv8-timer` | the virtual timer's interrupt (third entry) | yes |
| `arm,cortex-a15-gic` or `arm,gic-400` | distributor and CPU interface | yes |
| `virtio,mmio` | registers, one interrupt and its trigger type. Up to four disks, one console and one source of entropy are used, the first of each in the tree's order | no; without a disk there will be nothing to boot |
| `/chosen`, `stdout-path` | nothing: the firmware does not read it. EBBR requires it for the operating system | see gap G5 |
| `arm,pl011` | debug console on QEMU: the first one, if there is one. The firmware never waits for it, so it must accept every byte at once, as QEMU's does | no |
| `arm,pl031` | the clock on QEMU: the first one, if there is one. It is read and set only for `GetTime` and `SetTime` | no |

Nodes whose `status` is neither absent, `okay` nor `ok` are ignored. Others are ignored
too: the firmware touches no register that is not in this table.

**What the operating system gets** is a byte-for-byte copy of the tree, as a UEFI
configuration table in `EfiACPIReclaimMemory`. The firmware edits nothing.

Ranges in `/reserved-memory` marked `no-map` are `EfiReservedMemoryType`. The others, the
pool among them, are `EfiBootServicesData`, so the operating system learns of them from the
device tree, as Linux expects.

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
| End | resets every device in `ExitBootServices` and waits until its status reads 0 |

Every queue and buffer for a device with a pool lies in that pool, and data is copied in
and out. The pool is mapped as normal write-back, inner-shareable memory. The firmware
takes areas of whole pages from it, one after the other, around whatever else is reserved there:

| Device | Area |
|---|---|
| Disk | 65 pages: its queue, and four buffers of 64 KiB |
| Console | 3 pages |
| Entropy | 1 page |

**The smallest pool** for one of each is 69 pages, 276 KiB, and 65 pages more for each further disk.
A device that finds no room is not used.

Disks are raw, with 512-byte or 4,096-byte blocks. They are read at the start, to find the
partitions and the FAT volumes, and again after a program has written to them (D47). The sectors of a volume have to be as large as the blocks.

## 6. Smallest RAM

**The firmware needs 8 MiB.** That is `image_size` (1,472 KiB), 192 KiB for the part that stays for the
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

A restricted pool comes on top, since the operating system uses it for nothing else.
**Recommended: 512 MiB, and the pool.**

## 7. What the firmware promises Odo

- It uses only the devices in the device tree, and makes no hypervisor call but PSCI.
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
| Pool | none | by default |
| Console | PL011, named by `stdout-path` | virtio console |
| Clock | PL031 | planned; type not specified |
| Other devices | flash, PCIe, GPIO and more, which the firmware ignores | none |

QEMU's devices can reach all of RAM, so a test with a pool in the device tree cannot show
that a buffer outside it fails. The tests check each address the driver writes instead, and the disk
that lies (`scripts/hostile_disk.py`) checks each one in its queue.

All three distributions were also started by hand on a machine closer to Odo's: a restricted pool of 64 MiB, four
virtio slots, no PL011, and `iommu_platform=on`, so that every device offers `ACCESS_PLATFORM`. Each came
to a login prompt on the virtio console. The interrupts were still edges.

## 9. Where Odo's specifications are silent or disagree

For the maintainer. G1 to G5 are as they were at Odo 0.1.39, and G10 is answered in part. None blocks this project. G1 to G4 matter to Odo's own Linux guests, with
or without this firmware.

| # | What | Why it matters | Suggested answer |
|---|---|---|---|
| **G1** | **`VIRTIO_F_ACCESS_PLATFORM` (bit 33) appears nowhere.** `VirtioTransport` requires only `VERSION_1` | Linux's virtio core uses the DMA interface, and so the restricted pool, only for a device that offers this feature. Without it Linux gives the backend addresses anywhere in RAM, and a backend that sees only the pool fails every request ([discussion among the maintainers](https://lore.kernel.org/all/YtbXxl8STUtQkacb@google.com/T/)) | Offer it, and require it, on every device that has a pool |
| **G2** | **`Queue.valid` accepts a queue anywhere in RAM** (`Odo/Spec/VirtioTransport.lean`), while under D10 the backend sees only the pool | A queue outside the pool is enabled by the monitor and refused later by the backend. The guest sees `QueueReady = 1` and then silence | Check the queue against the pool when the device has one, so that the refusal is visible |
| **G3** | **Memory attributes.** Nothing says how a backend maps the pool, that virtio nodes carry `dma-coherent`, or that images are cleaned to the point of coherency | Once Linux uses the DMA interface (G1), it maps queues uncached on arm64 unless the node says `dma-coherent`, and a cached backend and an uncached guest see different data. An image that is not cleaned may be read stale, since the MMU is off | State write-back, inner-shareable mappings; put `dma-coherent` on every virtio node; have the loader clean image and tree |
| **G4** | **When a reset is finished.** `writeStatus` shows status 0 at once, and the backend is told by an `Effect` | Virtio lets a driver reuse queue memory once the status reads 0. A backend that has not let go yet can still write into memory the guest already reuses | Answer the write only after the backend has let go, or make status read nonzero until then |
| **G5** | **`/chosen/stdout-path`.** The board's console is a virtio device; VM12.10's UART is for development only | EBBR requires the property. With no UART, a kernel command line that names only `ttyAMA0` has no kernel console, though a login prompt can still appear on `hvc0` | Say what the property names on a release board. The firmware uses the virtio console with or without it |
| G6 | The clock (VM16.11) has no device type | The firmware needs a driver, and Linux too | PL031, which QEMU `virt` has and Linux drives |
| G7 | Which block and console features are offered, the queue limits, and what an empty slot shows | Fixes what can be negotiated | Offer `BLK_SIZE`, `FLUSH`, `SEG_MAX`, `SIZE_MAX`; at least 64 entries a queue; no node for an empty slot |
| G8 | How large the pool is | Bounds the firmware's requests in flight. Linux needs far more than the firmware does | At least 276 KiB for the firmware (section 5), and more for Linux |
| G9 | A restart clears all guest memory (VM18.5) | Variables are lost at a restart, not only at power-off. So `BootNext` can never take effect, and an installer cannot leave a boot entry. Every boot uses the fallback path | Accept it for now; persistent variables, on a small disk of their own, are step 11 of the [plan](../planning/PLAN.md) |
| G10 | The loader's placement is specified now (`Odo/Spec/KernelImage.lean`) and fits section 1: it honors `image_size`, and keeps the tree at most 2 MiB and aligned. The state at entry was not found specified | `x1` to `x3` have to be 0, the MMU off, and image and tree cleaned | Section 2 above |
| G11 | What an access to an unclaimed address does is manifest policy (VM12.4) | It may stop the guest | None needed: the firmware makes none |

## 10. Where Odo and the brief for this project differ

- The brief says that every device register access costs a trip to the monitor. Under Odo's
  D11, a write to `QueueNotify` stops in the kernel and does not reach the monitor. Both are
  counted separately in the measurements.
- Odo's devices follow Virtio 1.2 and the brief says version 1. They mean the same: the
  feature `VERSION_1` and register version 2.

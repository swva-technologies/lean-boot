<!-- SPDX-License-Identifier: MIT -->
# Threat model

Startup, the device tree reader, the page tables, the memory map, the handle table, the program
loader, events, the boot services table, the virtio devices, partitions, FAT, files, variables, the
boot manager and the runtime services are built. "Proved" means that a statement in
[`Promises/Spec.lean`](../lean/LeanBoot/Promises/Spec.lean) covers it, and all of those are proved.

## What is protected

The guest, from the firmware's first instruction until it starts the first program from
the disk. In that time the firmware reads a disk that someone else may have written and
talks to device backends that may be compromised. Neither may take over the guest.

What is **not** at stake is every other guest. The firmware runs at EL1 inside one
virtual machine. Odo's isolation theorem covers whatever code a guest runs, so a bug here
costs only this guest. No proof here is an assumption of that theorem, and none may
become one.

## Attackers

| Attacker | Controls | What it wants | Answer |
|---|---|---|---|
| Whoever wrote the disk | Every byte of it: partition tables, FAT, file names, programs | Code in the guest, or a guest that never finishes booting | Proved cores for partitions, FAT, names and the program loader. The program itself is trusted once started. With Secure Boot only a program starts whose hash is in the image, or in a list that the owner of the guest has signed. Without it any does |
| A compromised device backend | Every byte of the shared pool or window, at any time; the order, number and content of completions; the configuration registers; when interrupts come | Memory outside of it, or confusion between requests | All queues and buffers lie there. Each field is read once, copied out, then checked by the queue core, or by the core for what devices state. A completion counts only for a request that is pending, and data only if the device says that it wrote all of it |
| A backend that does nothing | Its own silence | To hang the guest | A time limit on every request, after which the device is reset and reported as failed |
| Whoever wrote the device tree | All of it | Memory outside the tree, or RAM and registers that overlap | Proved reader and memory map. Odo writes the tree and is trusted to describe the machine truthfully; the proofs make a malformed tree harmless to parse, not a lying one true |
| Whoever set a variable | Names, values, `BootOrder`, load options, and with them whether shim believes that Secure Boot is on | A boot that never ends, or a full store that corrupts others | Proved store and boot order. Without a disk for them, variables do not outlive the guest's power, so only a program in the same boot can set one. With one, whoever can write it can set any lasting variable for the next start. Nobody can set those of Secure Boot, and with it on, settings that only programs before the system can see do not come from the disk (D77) |
| A UEFI program | The same privilege as the firmware | Anything | **None. See below** |

## Where the proofs stop

A UEFI program, such as shim, GRUB or a kernel's boot stub, runs at EL1 with the same
privilege as the firmware. It can overwrite the firmware, its page tables and its state.
No theorem here can prevent that.

So from the first program started, every theorem about the firmware's own state assumes
that **the program respects the memory map**: it writes only to memory it was given, and
leaves page tables, vectors and interrupt registers alone, except as UEFI allows.

The firmware still checks what UEFI says to check, because programs have bugs. That is
robustness, not a security boundary. Without Secure Boot, whoever can write the disk
chooses what boots.

**With Secure Boot,** the first program is one that the owner of the guest listed. One list is in the image, whose hash Odo checks, so neither
the disk nor a variable can change it. A second list can be on the disk, and counts only if it is signed with the owner's private key and its number is not below the one in the image.
`decision_safe` says that nothing else has a part in the answer. Four things about it are not proved: that nobody finds two files with one SHA-256 hash, that
nobody signs without the key, that Rust asks before it loads, which review, tests and planted faults hold, and that the listed program starts only what it should. An old program that
is still listed still starts, with the faults it had.

**Whoever can write the disk can put an old signed list back,** and the firmware cannot tell, since the guest has no storage that such a person cannot turn back too. The lowest
number in the image is the only thing that ends a list. They can also delete or damage the file. Then only the image's own list counts, and a guest whose shim is newer than that does
not start.

What stays true against a hostile disk even then is that the firmware's own reading of it
was correct. What stays true against a backend is that the firmware's own requests were
handled correctly. A program's own use of a device is its own concern.

## What is not covered

- **The data a device returns.** A backend can serve a changed disk, or change what it
  serves between two reads. The proofs say that the firmware handles any bytes safely, not
  that they are the right bytes. A guest that needs that must encrypt or authenticate its
  disk.
- **Entropy quality.** The random numbers come from the entropy device's backend.
  A compromised one can choose them. Linux mixes them with its own sources.
- **Whether a completed read wrote anything.** A device can claim that it filled a buffer
  it left alone. Buffers are cleared before reuse, so no earlier data shows through.
- **An old completion for a new request.** Virtio has no request numbers. If a backend
  repeats an entry whose descriptor is in use again, the firmware takes it as the new
  request's completion. That gives the backend nothing it could not do by answering early.
- **Side channels and time.** Work is bounded and counted. It does not take the same time
  for every input.
- **Availability.** A backend or a disk can always make a boot fail. It cannot make the
  firmware run for ever.
- **Memory after a warm start.** The firmware does not clear RAM it did not use.

## What is trusted

- Lean's kernel, and the axioms `propext`, `Classical.choice` and `Quot.sound`.
- Lean's compiler to C, the C compiler and linker in its toolchain, and Rust 1.94.1.
- Three lines of C that connect a core to memory: a load of a byte, a load of a word and a store of a word. Cada has a load and a store of its own for
  its heap. Nothing proves that they do what the Lean definitions beside them say. CI holds each to the one instruction that it must be (D81).
- The processor, the GIC and the timer behave as Arm specifies, and Odo builds the machine
  that [`PLATFORM_CONTRACT.md`](PLATFORM_CONTRACT.md) describes.
- That the specifications say what UEFI, FAT, virtio and the device tree standard mean.
  Review and real disks are the evidence.
- That the drivers tell a device of no address but those that the queue core gave and the pages of
  its queues. The tests ask QEMU for the addresses that its devices were given, and start the distributions
  on a machine whose devices refuse all others.
- **All Rust and assembly in the firmware.** It calls the cores in the right order with
  the right buffers, carries out exactly what they answer, and turns on the page tables and
  exceptions. Tests and review cover it, not proofs. In fourteen places it also decides something on
  data from outside:
  - `plan.rs` takes the first console, interrupt controller and timer that the proved reader
    found, and refuses a timer whose interrupt is not one of a processor's own. Whether their
    registers can be mapped is the core's answer.
  - `shared.rs` finds the pool or the window that a device names among what the proved reader found, and
    whether an entry of the reservation block sets it aside. Where the area lies in it, or whether an
    allocated one is inside, is the core's answer.
  - `kept.rs`, and `lasting.rs` in the runtime part, find the disk for variables, and see that no other virtio device names its pool. They choose the order in which the disk is
    read, written and flushed, and take the variables away that only the firmware may write. Whose the disk is, which copy counts, what
    is in it, and whether the pool's size and place are right, are answers of cores.
  - `lean-boot-blocks` asks the regions of small blocks in turn, and takes a new one from the map when none has room. Which
    allocator a call is for, and whether an address is in a region, is the answer of a core (D70).
  - `pointers.rs` decides whether a program's pointer can be used.
  - `events.rs` and `opens.rs` keep the events, and who uses which protocol.
  - `protocols.rs` compares device paths, whose nodes it walks with a limit of 4,096 bytes, and
    `paths.rs` takes them apart and describes them. They come from programs.
  - `lean-boot-virtio`, the drivers, follow the order in which a device is started, compare
    registers that they read back, and give up when time is over.
  - `text.rs` turns a program's text into what a terminal understands.
  - `partitions.rs`, `volumes.rs` and `files.rs` read the blocks that the cores for partitions, FAT
    and names ask for, and hand them over. They keep blocks in a cache, take the path of a file
    apart, go from one directory to the next, and choose the order in which the tables of a disk are
    tried. Which blocks belong to a partition or a file is only ever an answer of a core.
  - `filesystems.rs` compares what the cores say of a disk that was written to with what they said
    before, to tell which partitions and file systems are still the same (D47).
  - `order.rs` compares names for programs. The firmware itself finds files by the proved core.
  - `manager.rs` finds the devices that the path of a load option means, by comparing its bytes
    with the paths of the partitions and file systems. Which option is tried when, and where the path is
    in the option, are answers of cores.
  - `hii.rs` and `strings.rs` keep the lists of the HII protocols, compare languages and fonts, and
    build a new package when a program adds or changes a string. What is in a package, and whether a list is
    taken, is the answer of a core. All of it comes from programs, never from a disk or a device, and
    nothing the firmware does depends on it.
  - `addresses.rs`, in the runtime part, finds the part's new address in the map that the operating
    system passes to `SetVirtualAddressMap`, and those of the registers and the memory for the disk that keeps variables.

**Small blocks share pages** (D70). A program that writes past the end of one can change another of the same kind, which may be the
firmware's or another program's. It could before too, by any address: programs run at the firmware's privilege, and data pages are
open to all of them. What the firmware remembers of the regions lies in its own data, where the services refuse a program's
pointers.

**What the page mapping core leaves to Rust.** The core decides what is mapped and with which
rights, and writes the tables. Its proof covers the entries as the processor reads them, by a walk
that `Promises/Spec.lean` spells out. Outside the proof are:

- the store of an entry that comes to name a new table, in `lean-boot-mapping`. The core says which
  entry and which value, and the proof assumes that both are stored after every call. The old entry
  has to leave the processor first, which `pages.rs` does;
- dropping what the processor holds of old entries, after every change;
- the registers that turn the tables on and say what each memory type means;
- that the caller names the firmware's parts truly, tells all RAM first, and stops if a call is
  refused. A wrong order is refused by the core. RAM that nobody tells it of it cannot know;
- which use a program's pages get. The core gives memory that is both writable and executable only
  for the use that decision D8 names, and `services.rs` asks for that use only for memory that a
  program allocates as code.

`unsafe` is in thirty-three files of the firmware, and in two of Cada's that are linked with it. `scripts/check_unsafe.py` lists them, each with its
number of uses, and fails if either changes. They hold startup, turning on and
changing the page tables, device registers, memory that devices share, the processor's own
registers, calls into programs, pointers from programs, the one shared state, the services of the runtime part, and
the faces of the twenty-three cores that the firmware uses. QEMU does not model
caches, so the cache maintenance at startup and after loading a program is held by review alone.

[`HANDBACK.md`](HANDBACK.md) lists each Rust module that handles raw pointers.

**Hostile input, end to end.** `scripts/test_hostile.py` starts the released image with 160 device trees and 160
disks that are damaged from fixed seeds, and 400 times with a disk whose backend lies, 200 times with such a disk for variables, and 200 times with one on which an operating system saves: it answers another request, twice,
never or falsely, changes the queue and the data at any time, and states sizes that make no sense. The firmware
has to come to an end each time without a fault of its own, and give the backend no address outside
of the pool. The disk for variables, whatever it does, must not keep the guest from booting, and a save at run time works or fails and says which. That is evidence for the Rust between the cores, not a proof.

## After boot services

The runtime part stays in memory that the operating system maps for it. The system trusts it, as any
firmware, and it trusts the system: it uses the addresses that it is given without a check, because
the page tables are not the firmware's any more. It writes nowhere but to its own data, to where
the caller asks, and to the disk for variables with its pool and registers. From then on only variables that last and are for run time can change,
which is proved of the core (`variables_safe`), and only if there is such a disk.

**The operating system can write that disk's pool and registers,** since they are in its memory. So it can keep a save from working, or have the disk read and written
inside of the pool as it likes. It could as well set the variables. A disk that lies can make a save fail or take 5 seconds, once until the next start.

## Pointers from a program

A program passes addresses, and UEFI lets many of them be anything. What the firmware
checks: all of the range is mapped as memory, can be written if the call writes, and is not the
firmware's own data; the address of a function is code; a handle is open; an event or a
protocol registration is one it gave out; a buffer size is large enough. What it cannot
check: that an address the program passes is the program's own memory, that an interface it
installs works, or that a function returns. A device path is read with a length limit.
[`SERVICES.md`](SERVICES.md) lists the checks call by call.

Programs run on the firmware's stack, as UEFI has it, so the stack is the one part of the
firmware's memory that their pointers may name.

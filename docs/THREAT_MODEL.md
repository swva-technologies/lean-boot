<!-- SPDX-License-Identifier: MIT -->
# Threat model

Startup, the device tree reader and the memory map are built, and the promises of the last two
are proved. The rest
is not built yet: there, "proved" means that a statement in
[`Promises.lean`](../lean/LeanBoot/Promises.lean) will cover it once its step is done.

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
| Whoever wrote the disk | Every byte of it: partition tables, FAT, file names, programs | Code in the guest, or a guest that never finishes booting | Proved cores for partitions, FAT and the program loader. The program itself is trusted once started, because nothing here checks signatures |
| A compromised device backend | Every byte of the shared pool, at any time; the order, number and content of completions; the configuration registers; when interrupts come | Memory outside the pool, or confusion between requests | All queues and buffers lie in the pool. Each field is read once, copied out, then checked by the queue core. A completion counts only for a request that is pending |
| A backend that does nothing | Its own silence | To hang the guest | A time limit on every request, after which the device is reset and reported as failed |
| Whoever wrote the device tree | All of it | Memory outside the tree, or RAM and registers that overlap | Proved reader and memory map. Odo writes the tree and is trusted to describe the machine truthfully; the proofs make a malformed tree harmless to parse, not a lying one true |
| Whoever set a variable | Names, values, `BootOrder`, load options | A boot that never ends, or a full store that corrupts others | Proved store and boot order. Variables do not outlive the guest's power, so only a program in the same boot can set one |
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
- The load and store functions that connect a core to memory.
- The processor, the GIC and the timer behave as Arm specifies, and Odo builds the machine
  that [`PLATFORM_CONTRACT.md`](PLATFORM_CONTRACT.md) describes.
- That the specifications say what UEFI, FAT, virtio and the device tree standard mean.
  Review and real disks are the evidence.
- **All Rust and assembly in the firmware.** It calls the cores in the right order with
  the right buffers, carries out exactly what they answer, and sets up page tables and
  exceptions. It decides nothing on outside data. Tests and review cover it, not proofs.

`unsafe` is in five files of the firmware, which `scripts/check_unsafe.py` lists: startup,
page tables, device registers, and the faces of the device tree reader and the memory map. QEMU does not model
caches, so the cache maintenance at startup is held by review alone.

The hand-back to Odo in step 8 lists each Rust module that handles raw pointers.

## Pointers from a program

A program passes addresses, and UEFI lets many of them be anything. What the firmware
checks: required pointers are not null and are aligned; a handle is open; an event or a
protocol registration is one it gave out; a buffer size is large enough. What it cannot
check: that an address the program passes is the program's own memory, that an interface it
installs works, that a notification function returns, or that a device path it builds in
memory ends. Device paths are read with a length limit. Step 4 lists the remaining cases
call by call in [`SERVICES.md`](SERVICES.md).

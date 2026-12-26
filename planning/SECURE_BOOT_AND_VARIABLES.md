<!-- SPDX-License-Identifier: MIT -->
# Proposal: Secure Boot and persistent variables

**Status: a proposal, 26 December 2026.** Nothing in it is built, and nothing is promised until the
maintainer decides. It is step 9 of the [plan](PLAN.md). The numbers marked "tried" come from a
prototype that was thrown away, on QEMU.

## 1. What is proposed

1. **Secure Boot by a list of hashes, without signature code.** The owner of a guest lists the SHA-256
   hashes of the programs that may start. The firmware starts nothing else. UEFI allows this form of entry
   in its database `db`. In practice the list holds one program, the distribution's shim. shim then checks
   GRUB and the kernel by the distribution's signatures, with its own code, so kernels can be
   updated freely.
2. **The list is part of the image file.** Odo's manifest already states the hash of that file, so the list is as
   trustworthy as the manifest. The guest cannot change it for the next start. Odo needs no new code, and its
   decision D13 stands.
3. **Persistent variables in a file on the guest's own disk,** in the format that EBBR defines. The operating system writes
   the file, by a method that EBBR's next draft describes. Nothing about security depends on it.
4. **Signature code only if a guest must update its own shim.** Section 5 says what it takes.

The three choices are in section 9.

## 2. What was tried

A prototype allowed programs by hash and told the guest that Secure Boot is on. It started the three
pinned images:

| | Debian 13 | Ubuntu 24.04 | Fedora 45 |
|---|---|---|---|
| shim | 16.1 | 15.8 | 16.1 |
| Programs that the firmware itself is asked to load | shim | shim, twice | shim |
| Login prompt | yes | yes | only with room for 4,096 entries in the memory map, see below |
| Linux says that Secure Boot is on, and locks itself down | yes | yes | yes, in that run |
| The most entries in the memory map (1,024 fit) | 655 | 980 | more than fit: 1,042 when 4,096 fit |
| The same without Secure Boot, from step 8 | 88 | 102 | 131 |

- **A changed shim is refused.** With one bit of Debian's shim changed, the firmware refused it, found nothing
  else to boot and powered off.
- **The memory map has to change first.** shim's signature check keeps hundreds of small blocks of memory. Each takes an
  entry of the map (D19). With Fedora the map was full, two blocks were refused, and shim
  called a good kernel unauthorized. With room for 4,096 entries Fedora came to its login prompt too.
  This is the risk that the plan names, and Ubuntu is 44 entries away from it.

## 3. What Secure Boot protects

**Without it,** whoever can write a guest's disk, or serve its blocks, chooses the first program and so
owns the guest.

**With it,** the first program is one that the owner listed. If that is shim, then GRUB and the kernel are ones that the
distribution signed. An intruder with root in the guest can no longer put an unsigned kernel or boot loader in place that survives a
restart.

**It does not protect the rest of the disk.** In the three images nothing checks GRUB's configuration, the
kernel's command line, the initial file system or the root file system. Whoever writes the disk can still
change those, and get root in the guest under a genuine kernel. Closing that takes one of these, in the guest:

- a **unified kernel image**, one UEFI program that holds the kernel, the initial file system and the command line. Its hash
  can be listed directly, without shim, and covers all three. The root file system then needs dm-verity or
  encryption;
- an encrypted disk, whose key does not come from the disk.

**It is no part of Odo's isolation.** Another guest is as safe with it as without it.

**It ends where a program starts.** A listed program has the firmware's own privilege. A flaw in it is a
flaw in the guest, and the answer is to take it off the list.

## 4. Secure Boot by hashes

### The check

`LoadImage` computes the Authenticode hash: SHA-256 over the whole program except its checksum, the
entry that points to its signatures, and the signatures. If the hash is not in the list, `LoadImage`
returns `EFI_ACCESS_DENIED`, and the boot manager goes on to its next choice. It applies to every program,
whether it comes from a disk or from memory. The file is copied out of the shared pool first, and the copy
is what gets hashed and loaded, so a backend cannot swap it in between.

### Where the list is kept

| Place | Who can change it | Verdict |
|---|---|---|
| **A page inside the image file** | whoever writes the manifest | **Proposed.** One page holds 126 hashes. A script fills it in and states the new file's SHA-256. Without a list, the released image behaves as today |
| The device tree | whoever writes the manifest, through Odo's code | Works, but Odo's manifest, its generator and the tree reader all need a new field |
| Variables that signed updates can change, as on a PC | the holder of a signing key | Needs the signature code, and storage that the guest cannot write. The guest has none: its operating system runs at the firmware's privilege, and can write its RAM and its disks |

The list needs no second list of forbidden hashes. To forbid a program, take it off.

### What the guest sees

`SecureBoot` is 1, `SetupMode` is 0, and `db` holds the list in UEFI's format, which shim reads. All are
read-only. `PK`, `KEK` and `dbx` are absent, and writing any of these names fails. This is **not the whole of UEFI's Secure
Boot**, which includes signed updates. EBBR makes Secure Boot optional but wants all of UEFI's if it is
there, so `SERVICES.md` would list the difference.

### What it costs the owner

- **A new shim needs a new list, before the guest restarts.** Debian's
  [changelog](https://tracker.debian.org/media/packages/s/shim-signed/changelog-1.511deb13u1) shows eight new signed builds of
  shim since April 2019, about one a year. List the old and the new one, update, then remove the
  old one. A guest that updates its shim alone does not start again until the list is changed, so hold
  that package back.
- **A new list is a new image file,** so a new manifest. In Odo the manifest is part of the board's boot image.
- **Linux locks itself down,** so it refuses unsigned kernel modules. Keys that a guest adds for its
  own modules (MOK) would not last, as section 7 explains.

### What would be proved

| Core | Promise, in plain words |
|---|---|
| SHA-256 | It equals FIPS 180-4 on every input. Odo has this proof already: 245 lines of specification, 138 of core, 520 of proof |
| What is hashed | The ranges that are hashed are those that Authenticode names, inside the file, in order, and none twice. A file whose ranges make no sense is refused |
| The decision | A program is allowed exactly if its hash is in the list. The answer depends on the list and the program's bytes, and on nothing else: no variable, no disk, no time |
| The loader, one new promise | Two files that agree on every hashed byte load as the same program. So the bytes left out of the hash cannot matter |

Two things cannot be proved. That nobody finds two programs with one hash is an assumption about SHA-256. That Rust asks for the
decision before it starts a program is Rust, held by review, a test and a planted fault.

### The cost at run time

Odo's SHA-256 takes 75 instructions a byte, by its own measurement. The three shims have 0.98 to 1.04 million hashed bytes, so
**73 to 78 million instructions, where a start until shim now has a budget of 10.3 million** (D61). It is 1 to 2.3 % of all
instructions until boot services end. The check would get a budget of its own, after it is measured.
The processor's SHA-256 instructions would be faster, but they would be trusted assembly. That is not proposed.

## 5. What signatures would need

With them a guest could update its shim by itself, and the image would work with stock media unprepared.

**What is on the disks today.** All signatures on the three shims are RSA with 2,048-bit keys, exponent 65,537, and
SHA-256, in a PKCS #7 container with two certificates.

| | Signed under | |
|---|---|---|
| Ubuntu 24.04 | Microsoft's CA of 2011 only | that CA [ended in June 2026](https://www.redhat.com/en/blog/expiration-secure-boot-signing-certificates-2026), so the check has to ignore dates, as is usual |
| Debian 13 | both | |
| Fedora 45 | Microsoft's CA of 2023 only | |

So both CAs would have to be trusted.

| Code needed | What would be proved |
|---|---|
| RSA verification: numbers of 2,048 to 4,096 bits | It accepts exactly if `s < n` and `s^65537 mod n` is the one right padded block for the hash, over Lean's natural numbers, for every odd `n`. The whole block is compared, so no forged padding passes. All inputs are public, so timing gives nothing away |
| A reader for DER, X.509 and PKCS #7, as narrow as real files allow | It stays inside the file, always stops, and accepts only the one encoding of what it returns. What it does not know, it refuses |
| The chain | An accepted program has a signature by a key in a certificate that a listed CA signed, or that is listed. Nothing on the refused list is in the chain |
| Signed updates of `db` and `dbx` | Only a key that is allowed to can change a list, and never to an older one. This also needs storage that the guest cannot write |

**No proof covers** that RSA signatures cannot be forged, or that the CA signs only what it should.

**Size.** About 600 lines of core and 5,000 to 7,000 of proof. This is an estimate from the disk and file cores, which took 554
and 4,900. RSA itself would be cheap to run: two checks are about 314,000 inner steps, so likely 3 to 6 million instructions,
also an estimate.

**Why not first:**

- **It trusts more.** With Microsoft's CAs any shim that they signed for any distribution starts, old ones too, unless
  `dbx` forbids it. Microsoft's [list](https://github.com/microsoft/secureboot_objects) for arm64 has 26 hashes today, and somebody has to keep it current
  in every image. A list of allowed hashes has neither problem.
- **It is the largest parser yet,** on data that the attacker writes, before anything is trusted.
- **The formats are moving.** The UEFI Forum is [preparing](https://uefi.org/sites/default/files/resources/UEFI_PQC_Update_Whitepaper_Final.pdf) for signatures
  that resist quantum computers. RSA code proved now may need a successor.
- **Odo's D13** refuses hand-written public-key code. This would be in the guest and not in Odo, so D13 does not
  forbid it, but its reasons apply.

Everything in section 4 is needed for signatures too, so starting with hashes wastes nothing.

## 6. Persistent variables

**What they are for.** An installer, `efibootmgr`, or a "restart into this entry once" sets `BootOrder`, `Boot####` or
`BootNext` from the running system. Today that fails, and the firmware always starts the
fallback program. All three distributions boot that way, so this is a convenience. Nearly all the writers are
in the operating system, so **variables that only programs before it could write would be of little use.**

| Where | For | Against |
|---|---|---|
| **A file on the EFI partition** | Odo changes nothing. The settings travel with the disk. EBBR defines the format, and its [next draft](https://github.com/ARM-software/ebbr/blob/main/source/chapter5-variable-storage.rst) describes the method, which U-Boot uses | The system's tools have to help. `libefivar`, which `efibootmgr` uses, does in the pinned Debian and Fedora images, but not in Ubuntu 24.04. Programs that write variables without it, such as systemd's, are not saved |
| A small virtio disk of its own | Works with every system and tool | Odo has to add a device, marked as reserved in the device tree, and a pool for it. The runtime part, which touches no device today, needs a virtio driver that runs at the system's addresses |
| Memory that Odo keeps over a restart | Simple in the guest | Lost at power-off, and Odo clears a guest's memory at a restart (VM18.5) |

**Proposed: the file.** How it would work:

1. At the start, the firmware looks for `ubootefi.var` on the first EFI partition that has it, and a proved core reads it.
   A file that is missing or damaged means no variables, never a failed boot.
2. In the running system, `SetVariable` changes the copy in memory. The library then reads the
   variable `VarToFile`, which holds the new file, and writes it to the disk.
3. Before the operating system runs, the firmware has to save changes itself, above all that `BootNext` was used. The FAT code cannot
   write and would not learn to. The firmware **overwrites the blocks that the file already has**, and never changes
   the allocation table or a directory. The file always has one size, padded, which the format allows, so it always fits.
4. If the use of `BootNext` cannot be saved, it is not followed. Otherwise the guest could start the wrong entry for ever.

**The file has to exist once.** Neither the firmware nor `libefivar` creates it. Whoever prepares the disk does, with one command.
Without it, all is as today, and `SetVariable` still fails in the running system instead of losing what it was given.

### What would be proved

| Subject | Promise |
|---|---|
| Reading the file | Inside the file, always stops. What is read from a file that the store wrote is what the store held |
| Writing the file | Its length and checksum are right. It never exceeds the fixed size |
| Which blocks are written | Only blocks that the file's own chain names, all inside the partition |
| The store, a **changed promise** | Today `read_only_after` says that every write fails once boot services end. It would say that only variables marked both non-volatile and for run time can change. This needs its own mention in the pull request that does it |

**Not covered.** A power cut during a write can lose the settings; the checksum finds that, and the fallback boots. CRC-32 is
no protection against someone who changes the file on purpose. On a damaged disk where two files claim the same block,
a write to one changes the other. If a guest has two EFI partitions, the system may save to the one that the firmware does
not read.

This would change D13 of this project, by which the firmware itself writes nothing to a disk. The runtime part still touches no device.

## 7. How the two meet

The variable file can be written by the guest, and by whoever writes the disk. So:

- **The list never comes from it.** `SecureBoot`, `SetupMode`, `PK`, `KEK`, `db` and `dbx` in the file are ignored. The promise on the decision in
  section 4 makes that a theorem.
- **Variables that only boot programs may see are not loaded from it while Secure Boot is on.** shim trusts them:
  `MokSBState` switches its checks off and `MokList` adds keys. It relies on a real machine's firmware to keep the operating system
  from writing them. Here an intruder could just edit the file. The price is that keys added in the guest do not last.
- **`BootOrder` and `Boot####` are free to change.** They choose among allowed programs only.

## 8. The work, if it is agreed

Each row is a pull request or more, and each core comes with its proof.

| Row | Work | Done when |
|---|---|---|
| 10.1 | Small blocks of memory no longer take an entry of the map each. Cada's slot pool is the first candidate | the three images hold no more than half of the map with Secure Boot on |
| 10.2 | SHA-256 | its promise is kept, and its cost is measured |
| 10.3 | What is hashed, the decision, and the loader's new promise | the promises are kept |
| 10.4 | The page for the list, the script that fills it in, the check in `LoadImage`, the variables | the three images start with Secure Boot on; changed programs are refused; a planted fault that skips the check is caught |
| 11.1 | Reading and writing the variable file | the promises are kept, and U-Boot's files are read |
| 11.2 | Loading at the start, saving before the system runs | a power cut at any write leaves a guest that boots |
| 11.3 | Writes at run time | `efibootmgr` in Debian and Fedora changes the boot order, and it holds after a restart |

Steps 10 and 11 do not depend on each other. Step 10 comes first because it is about security. Signatures, if ever, would be step 12.

**Row 10.1 is worth doing in any case.** Without it a boot loader that keeps a thousand small blocks fails.

## 9. What the maintainer decides

| | Choice | Proposed |
|---|---|---|
| 1 | Secure Boot by hashes, with signatures, or not at all | by hashes, with the list in the image file |
| 2 | Persistent variables in a file on the EFI partition, on a small disk of their own, or not now | in the file, after Secure Boot |
| 3 | Odo's SHA-256 is under the GPL and this project is under MIT. Release that core and its proof under MIT too, or write it again here | release it under MIT |

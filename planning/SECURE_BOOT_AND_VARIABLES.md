<!-- SPDX-License-Identifier: MIT -->
# Design: Secure Boot and persistent variables

**Status: decided on 26 December 2026. Rows 10.1 to 10.6 are built, in versions 0.11.0 to 0.13.0: the firmware starts only programs on the list in its image, if there is one, or on a list that the owner has signed. Of the variables that last, version 0.13.1 has the format of the disk with its proofs (row 11.1). Since version 0.14.0 the firmware reads the disk at the start and saves to it before the operating system runs (row 11.2). Saving at run time is left (row 11.3).** The maintainer made the choices in section 9. It is step 9 of the [plan](PLAN.md). The numbers marked "tried" come from a
prototype that was thrown away, on QEMU.

## 1. In short

1. **Secure Boot by a list of hashes.** The owner of a guest lists the SHA-256
   hashes of the programs that may start. The firmware starts nothing else. UEFI allows this form of entry
   in its database `db`. In practice the list holds one program, the distribution's shim. shim then checks
   GRUB and the kernel by the distribution's signatures, with its own code, so kernels can be
   updated freely.
2. **The owner's own key, for later changes.** A first list and the public half of a key are part of the image file, whose hash is in
   Odo's manifest. A newer list can lie on the guest's disk if the owner has signed it. So a new
   program needs no new image. The signature is SLH-DSA, a standard that is built from SHA-256 alone: no
   large numbers, no certificates, and nobody else's keys. The code is in the guest and not in Odo, whose decision D13 stands.
3. **Persistent variables on a small disk of their own,** which the operating system leaves alone. The firmware's runtime part
   writes it when the system calls `SetVariable`. Nothing about security depends on it.
4. **Signatures as on a PC only if a guest must update its own shim.** Section 5 says what they take.

The choices are in section 9.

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
  This is the risk that the plan named, and Ubuntu was 44 entries away from it.
  Since version 0.11.0 small blocks share pages (D70). Tried again with it, and with Secure Boot on, Debian and Ubuntu reach 32 entries and
  Fedora 45.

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
| **A page inside the image file** | whoever writes the manifest | **Proposed**, for the first list, the public key and the lowest number that a signed list may have. A script fills the page in and states the new file's SHA-256: `scripts/secure_boot.py`. Built (D73, D75). Without it, the released image behaves as today |
| **A file on the guest's disk, signed by the owner** | the holder of the owner's key | **Proposed**, for every later list. Anybody can delete or damage the file, and then only the image's list counts. Built (D75) |
| The device tree | whoever writes the manifest, through Odo's code | Works, but Odo's manifest, its generator and the tree reader all need a new field |
| Variables that signed updates can change, as on a PC | the holder of a signing key | Needs the code of section 5, and storage that the guest cannot write. The guest has none: its operating system runs at the firmware's privilege, and can write its RAM and its disks |

There is no second list of forbidden hashes. To forbid a program, take it off.

### The signed list

The file holds a number, the hashes and a signature. The firmware looks for it once at the start, on the first file system that has it, and
copies it before it checks it. It is taken if the signature fits the key in the image and its number is not below the
lowest one that the image states. Then its hashes are allowed beside those in the image. A list has a largest size,
so the work has a limit.

**An old list stays valid until the image says otherwise.** The guest has no storage that an intruder
cannot turn back, so the firmware cannot notice that an older signed list was put in place of a newer one. Allowing
a program needs only a signature. Withdrawing one for certain needs a new image, with a higher lowest number.

**One key serves the guests that may run the same programs.** A list that is signed for one of them is good for all with that key. Guests that
must differ get different keys.

**SLH-DSA** is [FIPS 205](https://csrc.nist.gov/pubs/fips/205/final). The parameter set proposed is
SLH-DSA-SHA2-128s: a public key of 32 bytes, a signature of 7,856, and no hash but SHA-256. Its design does not fall to
quantum computers. LMS ([RFC 8554](https://www.rfc-editor.org/rfc/rfc8554)) is smaller and also needs only a hash, but its signer
must never use a part of the key twice, and a restored backup is enough to do that. RSA and elliptic curves need arithmetic
on large numbers.

**Signing happens away from the guest,** by a script of this project on the owner's machine, `scripts/slh_dsa.py`. The private key never comes near the firmware, Odo or a
repository. Whoever has it can approve programs for every guest with that key, and nothing else. If it is lost or stolen, a new
image with a new key replaces it.

### What the guest sees

`SecureBoot` is 1, `SetupMode` is 0, and `db` holds all allowed hashes in UEFI's format, which shim reads. All are
read-only. `PK`, `KEK` and `dbx` are absent, and writing any of these names fails. This is **not the whole of UEFI's Secure
Boot**, which includes signed updates. EBBR makes Secure Boot optional but wants all of UEFI's if it is
there, so `SERVICES.md` would list the difference.

### What it costs the owner

- **A new shim needs a newly signed list, before the guest restarts.** Debian's
  [changelog](https://tracker.debian.org/media/packages/s/shim-signed/changelog-1.511deb13u1) shows eight new signed builds of
  shim since April 2019, about one a year. Sign a list with the old and the new one, put it on the disk, then update. A guest that updates its shim alone does not start again until the list is changed, so hold
  that package back.
- **A key to keep safe.**
- **Withdrawing a program is a new image file,** so a new manifest. In Odo the manifest is part of the board's boot image.
- **Linux locks itself down,** so it refuses unsigned kernel modules. Keys that a guest adds for its
  own modules (MOK) would not last, as section 7 explains.

### What would be proved

| Core | Promise, in plain words |
|---|---|
| SHA-256 | It equals FIPS 180-4 on every input. Built in version 0.11.1 from Odo's proof, which had 245 lines of specification, 138 of core and 520 of proof |
| What is hashed | The ranges that are hashed are those that Authenticode names, inside the file, in order, and none twice. A file whose ranges make no sense is refused. Built in version 0.11.2 (D72) |
| The signature | It accepts exactly what the verification of FIPS 205 accepts, on every input, in a fixed largest number of hashes. Built in version 0.12.1 (D74) |
| Reading the signed list | Inside the file, always stops. Every byte that is used is covered by the signature. Built in version 0.13.0 |
| The decision | A program is allowed exactly if its hash is in the image's list, or in a list that has a good signature and a number that is not too low. Nothing else on the disk, no variable and no time can change the answer. Built in version 0.13.0: `decision_safe` |
| The loader, one new promise | Two files that agree on every hashed byte load as the same program. So the bytes left out of the hash cannot matter. Built in version 0.11.2: the loader gets the same bytes for both |

Two things cannot be proved. That nobody finds two programs with one hash, or signs without the key, are assumptions
about SHA-256 and SLH-DSA. That Rust asks for the
decision before it starts a program is Rust, held by review, a test and a planted fault.

### The cost at run time

Odo's SHA-256 takes 75 instructions a byte, by its own measurement. The three shims have 0.98 to 1.04 million hashed bytes, so
**73 to 78 million instructions, where a start until shim now has a budget of 10.3 million** (D61). It is 1 to 2.3 % of all
instructions until boot services end. The signature adds about 2,100 short hashes on average and at most about 3,900, so some 10 to 19 million instructions. That is an estimate from the
parameters and Odo's number, not a measurement. The core that was built since takes 79 instructions a byte, so 77 to 82 million for the shims, and 5,410 for a hash of one block,
so 11 to 21 million for the signature. The core for signatures was measured with version 0.12.1: 10.9 million for one signature. The check by the list was measured with version 0.12.0: a start until shim takes 85 to 90 million, with a budget of 113 million (D73). With a signed list it was measured with version 0.13.0: 98 to 104 million, and with version 0.14.2, whose SHA-256 takes 38 instructions a byte: 53 to 56 million, with a budget of 70 million (D80).
The processor's SHA-256 instructions would be faster, but they would be trusted assembly. That is not proposed.

## 5. What signatures as on a PC would need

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

**Why they were not chosen:**

- **It trusts more.** With Microsoft's CAs any shim that they signed for any distribution starts, old ones too, unless
  `dbx` forbids it. Microsoft's [list](https://github.com/microsoft/secureboot_objects) for arm64 has 26 hashes today, and somebody has to keep it current
  in every image. A list by the owner has neither problem.
- **It is the largest parser yet,** on data that the attacker writes, before anything is trusted.
- **The formats are moving.** The UEFI Forum is [preparing](https://uefi.org/sites/default/files/resources/UEFI_PQC_Update_Whitepaper_Final.pdf) for signatures
  that resist quantum computers. RSA code proved now may need a successor.
- **Odo's D13** refuses hand-written public-key code. This would be in the guest and not in Odo, so D13 does not
  forbid it, but its reasons apply. SLH-DSA has no public-key arithmetic, which is the part that D13 warns of.

SHA-256, the ranges that are hashed and the check in `LoadImage` are needed here too, so section 4 wastes little if this is ever wanted.

## 6. Persistent variables

**What they are for.** An installer, `efibootmgr`, or a "restart into this entry once" sets `BootOrder`, `Boot####` or
`BootNext` from the running system. Today that fails, and the firmware always starts the
fallback program. All three distributions boot that way, so this is a convenience. Nearly all the writers are
in the operating system, so **variables that only programs before it could write would be of little use.**

| Where | For | Against |
|---|---|---|
| **A small virtio disk of its own.** Chosen (D64) | Works with every system and tool, through UEFI's own calls. The firmware writes nothing to the guest's own disk. Odo needs no new kind of device | Each guest that wants it has a second disk and a pool for it. The runtime part, which touches no device today, needs a small driver. The settings stay behind when only the main disk moves to another guest |
| A file on the EFI partition, by the method in EBBR's [next draft](https://github.com/ARM-software/ebbr/blob/main/source/chapter5-variable-storage.rst) | Odo changes nothing. The settings travel with the disk | The system's tools have to help. `libefivar` does in the pinned Debian and Fedora images, but not in Ubuntu 24.04. Programs that write variables without it, such as systemd's, are not saved. The file has to be prepared, and the firmware would write to the guest's own disk |
| Memory that Odo keeps over a restart | Simple in the guest | Lost at power-off, and Odo clears a guest's memory at a restart (VM18.5) |
| Emulated flash, as other virtual machines have | A known pattern | Emulation code in Odo that nothing else there uses |

### What Odo provides

- A virtio block device of at least 1 MiB that offers `FLUSH`. Its node in the device tree has `status = "reserved"`, which the Devicetree
  Specification defines as a device that works but belongs to other software. So the operating system leaves it alone.
- A restricted pool of its own for the device, which no other device names, also in a guest whose other devices have a window (D68). The
  window belongs to the operating system once that runs, so the runtime part must never use it. The firmware does not use a
  disk that has no such pool. The device's registers and the pool each lie in 64 KiB frames that nothing
  else shares, because the operating system maps them for the runtime part.

Odo has no row for this disk yet. The final contract is section 11 of [`PLATFORM_CONTRACT.md`](../docs/PLATFORM_CONTRACT.md).

A guest without such a disk behaves as today: `SetVariable` fails once the operating system runs.

### How it works

1. At the start the firmware looks at a reserved block device. It uses it only if it holds this format or its first 1 MiB is all
   zeros, so it never overwrites somebody else's data. A disk with neither is left alone. A new disk gets a mark first, so that a power cut in the first save cannot make it look like
   somebody else's (D76).
2. The disk holds **two copies** of the store, each with a number that counts up and a checksum. The firmware takes the newer good one.
   A save writes over the older one and then flushes, so a power cut leaves the last good copy. Two bad copies mean no
   variables, never a failed boot.
3. Before the operating system runs, the firmware saves its own changes, above all that `BootNext` was used. If that
   cannot be saved, `BootNext` is not followed. Otherwise the guest could start the wrong entry for ever.
4. `ExitBootServices` resets every device but this one. Its registers and pool are in the memory map as runtime memory, so the system gives the
   runtime part addresses for them.
5. In the running system `SetVariable` changes the store, saves it and then answers. If the save fails, the caller gets an error and the
   old value stays in memory. The disk may still hold the new one, if the device finished late.

**The driver at run time is small.** It makes one request at a time and asks for no interrupts. A save rings the device's `QueueNotify` register for the write and for the flush, and touches no other.
Sleeping is not possible there, so it looks at the queue's memory until the answer is there or a time limit has passed. This is an exception to this
project's rule never to wait by spinning. After the limit it does not use the device again.

### What was tried

A prototype on QEMU, with the reserved mark added to QEMU's device tree:

- An unmodified Ubuntu 24.04 kernel set a variable, read it after a restart, changed it, and read the new value after the next restart.
- Linux attached no driver to the reserved disk. Its log named only the main disk.
- Debian 13 comes to its login prompt with that disk attached.

The prototype kept one copy and no separate pool, and its queue code was written for the trial. Not tried: Odo, the Raspberry Pi 5, a power cut,
a slow or lying device, `efibootmgr`, and a system that hibernates. The last needs care: hibernation puts the runtime part's old memory
back while the device has started afresh. Row 11.3 has to find that out and either start the device again or refuse to write.

### What would be proved

| Subject | Promise |
|---|---|
| Reading the disk | Inside its buffer, always stops. What is read from a copy that the firmware wrote is what the store held. Built in version 0.13.1: `saved_variables_safe` |
| Which copy is taken and which is written | The newer good one is taken, and never the one that is written over. If the device keeps the order of a write and a flush, a cut at any point leaves the old store or the new one. Built in version 0.13.1: `saved_variables_safe`, as far as the checksum shows a cut copy |
| The queue at run time | The queue core that the firmware has now, with its promises. Linking it into the runtime part is new |
| The store, a **changed promise** | Today `read_only_after` says that every write fails once boot services end. It would say that only variables marked both non-volatile and for run time can change. This needs its own mention in the pull request that does it |

The order in which Rust calls these cores is checked by tests, as elsewhere. CRC-32 finds damage. It is no protection against someone who
changes the disk on purpose.

**What changes in the documents when it is built:** D13, by which the firmware itself writes nothing to a disk; the
[contract](../docs/PLATFORM_CONTRACT.md), by which every device is reset in `ExitBootServices`; and gap G9 in it.

## 7. How the two meet

The reserved mark is a request and not a lock: root in the guest can write the variables' disk, and so can whoever serves its blocks. So:

- **No list and no key ever comes from it.** `SecureBoot`, `SetupMode`, `PK`, `KEK`, `db` and `dbx` on it are ignored. The promise on the decision in
  section 4 makes that a theorem.
- **Variables that only boot programs may see are neither loaded from it nor saved to it while Secure Boot is on.** shim trusts them:
  `MokSBState` switches its checks off and `MokList` adds keys. It relies on a real machine's firmware to keep the operating system
  from writing them. Here an intruder could just write the disk. The price is that keys added in the guest do not last.
- **`BootOrder` and `Boot####` are free to change.** They choose among allowed programs only.

## 8. The work

The rows are steps 10 and 11 of the [plan](PLAN.md). They do not depend on each other. Step 10 comes first because it is about
security. Signatures as on a PC, if ever, would be step 12.

**Row 10.1 was worth doing in any case.** Without it a boot loader that keeps a thousand small blocks failed. It is done (D70).

## 9. What the maintainer decided

All on 26 December 2026.

| | Choice | Decided |
|---|---|---|
| D62 | Which kind of Secure Boot | a list of hashes, and the owner's own signing key |
| D63 | Whether Odo's SHA-256 may be used here | yes, under MIT, as all of Odo is since its version 0.1.42 |
| D64 | Where persistent variables live | on a small disk of their own |

<!-- SPDX-License-Identifier: MIT -->
# Decisions

"Maintainer" marks what the maintainer decided in the brief of 24 December 2026.
"Default" marks a technical choice made while planning; the maintainer can change any of
them by saying so. Numbers are never reused.

| ID | Decision | By |
|----|----------|----|
| D1 | The firmware runs in the guest at EL1, never in Odo's monitor | Maintainer |
| D2 | Cores are written in Lean, compiled to C and linked into Rust, without Lean's runtime | Maintainer |
| D3 | No third-party code. Cada, Lean-gz and Lean-sha256 may be used, each pinned to one commit and named in the dependency gate. Cada is used since version 0.11.0 (D70), and Lean-sha256 since 0.13.1 (D76) | Maintainer |
| D4 | MIT license. The repository was created with the text of GPL-3.0, which this replaces | Maintainer |
| D5 | UEFI 2.11 reduced to EBBR 2.4.0, with two known gaps: optical images, and the network protocol. So EBBR's conformance profile is not claimed | Maintainer; the last point is a default |
| D6 | One script, `scripts/check.sh`, is everything CI runs. CI runs its parts in jobs of their own, at the same time (D56) | Default |
| D7 | Every loop of a core goes through one shared function that counts its rounds | Default |
| D8 | Memory a program allocates as code may be writable and executable; no other memory may | Maintainer |
| D9 | A partition table with one bad or overlapping partition is refused whole | Default |
| D10 | A wrong map key stops `ExitBootServices` before any notification function runs | Default |
| D11 | Variables live in a 64 KiB store. The three distributions leave at most 7,224 bytes in it (step 8) | Default |
| D12 | With nothing to boot, the firmware says so and powers the guest off | Default |
| D13 | Block writes from a program are passed on. The firmware itself writes nothing to a disk, except to the one for its variables (D77) | Default |
| D14 | The device tree reader makes one pass and answers with a list of findings. No range of a property's value leaves it | Default |
| D15 | `llvm-nm` and `llvm-objcopy`, from the pinned Rust toolchain, are allowed tools | Default |
| D16 | Page tables use the largest entries that fit, with a 4 KiB granule | Default |
| D17 | A fault of the firmware is reported on the debug console and powers the guest off | Default |
| D18 | The memory map is one sorted table of 1,024 runs of pages, which is also what `GetMemoryMap` shows | Default |
| D19 | Each block of the pool has whole pages of its own, but for the small ones of D70 | Default |
| D20 | Memory is given out from the highest address down. The kinds that the 64 KiB rule names come in whole frames of 64 KiB, and are freed only as they were asked for | Default |
| D21 | A device tree whose ranges of RAM overlap is refused | Default |
| D22 | A handle is a number that is given out once. One table of 512 protocols holds all handles | Default |
| D23 | `Handles.Promise` gained the call that puts a new interface in the place of an old one | Default |
| D24 | The loader refuses a file whole if any page would be writable and executable, or if it has more than 96 sections. The headers are loaded as constants | Default |
| D25 | There is no regular tick. The timer interrupts when something is due | Default |
| D26 | Functions of events run at `TPL_CALLBACK` or `TPL_NOTIFY`, and at no other level | Default |
| D27 | Every pointer of a program goes through one module, which asks the page tables | Default |
| D28 | After `ExitBootServices`, the boot services return `EFI_UNSUPPORTED` | Default |
| D29 | Machines without a GICv2 and the virtual timer are refused | Default |
| D30 | What is mapped, and with which rights, is decided by a proved core, before step 5 | Maintainer |
| D31 | That core writes the page tables itself. Only the entry that names a new table is stored by its caller | Default |
| D32 | A device whose pages hold any byte of RAM, or of the firmware, is refused. At most 256 ranges of RAM are taken | Default |
| D33 | What a virtio device states of itself is judged by a proved core of its own, and the promises gained a list for it. The same core reads the keys of a terminal | Default |
| D34 | Up to four disks, one console and one source of entropy are used. Each has an area of whole pages of its own | Default |
| D35 | While the firmware waits for a device it sleeps, with interrupts masked, and handles them itself | Default |
| D36 | A device that does nothing for 10 seconds while it has work is reset, and the call fails. For the console it is 1 second, and the text is lost | Default |
| D37 | The console is the first virtio console. Without one, text goes to the PL011 and no key ever comes. Keys that are not ASCII are dropped | Default |
| D38 | Lean is version 4.37.1, for this project and for Odo, Cada, Lean-gz and seLe4n. It was 4.28.0 up to version 0.6.0 | Maintainer |
| D39 | CRC-32 is a small proved core here, until Lean-gz is on Lean 4.37.1 and can be pinned | Default |
| D40 | The first GPT is used, else a classic MBR, else the second GPT. A table that is refused ends the search | Default |
| D41 | The firmware itself looks at every disk at the start, and gives each partition a handle. A disk without a table is tried as one FAT volume | Default |
| D42 | At most 64 partitions, 16 file systems, 64 open files, and 255 characters from the root to a file. The cache holds 64 KiB of allocation tables and one block | Default |
| D43 | A FAT volume whose sectors are not as large as the disk's blocks is refused, and so is one whose sizes contradict each other | Default |
| D44 | A directory is copied into memory when it is opened, at most 2 MiB of it | Default |
| D45 | Where UEFI leaves something open about files, the firmware does what EDK II does with a disk that cannot be written | Default |
| D46 | Names are compared under the second collation protocol only, for English with the letters of Latin-1 | Default |
| D47 | A disk that a program has written to is looked at again, so new partitions and file systems show without a restart | Maintainer |
| D48 | The runtime services are a small program of their own, which the image holds as a file. It holds no address, and a program's own runtime driver cannot go on at new addresses | Default |
| D49 | The clock is a PL031. A proved core of its own turns seconds into dates and back | Default |
| D50 | Load options are read by a proved core of their own, and the promises gained a list for it. Where UEFI leaves something open about booting, the firmware does what EDK II does | Default |
| D51 | A program is loaded at a multiple of the alignment that it states | Default |
| D52 | The runtime services never use the register x18, and a gate reads their machine code to see it | Default |
| D53 | The HII database and string protocols are built in step 7 | Maintainer |
| D54 | The test of a Linux kernel takes Ubuntu's 6.8.0-31 from its package, by URL and SHA-256. `zstd`, which the setup needs already, unpacks it | Default |
| D55 | HII packages are read by a proved core, in a pull request of its own before step 8 | Maintainer |
| D56 | CI runs each part of `scripts/check.sh` in a job of its own, and the planted faults in four | Default |
| D57 | The three distributions are pinned by URL and SHA-256 and boot in CI for every pull request, not only nightly | Default |
| D58 | The disk that lies is a backend of our own, which QEMU reaches by its vhost-user protocol | Default |
| D59 | `image.sha256` states the image's digest. A gate builds the image in two directories and compares all three | Default |
| D60 | Instructions are counted by the processor's own counter, in a build with the feature `counted` that is never released | Default |
| D61 | The image's size, its memory, and the instructions and device accesses until the first program have budgets, about 25 % above version 0.9.0. CI fails above them | Maintainer |
| D62 | Secure Boot will allow programs by a list of hashes in the image, and by lists that the owner of the guest signs with a key of their own. Both are built (D73, D75); the design is in [`SECURE_BOOT_AND_VARIABLES.md`](../planning/SECURE_BOOT_AND_VARIABLES.md) | Maintainer |
| D63 | Odo's proved SHA-256 (its specification, core and proof) may be used here. It is the only code taken from Odo, all of which is under MIT since its version 0.1.42. Since D79 it comes from a library, and nothing here is copied from Odo | Maintainer |
| D64 | Variables that survive a restart will live on a small virtio disk of their own, which the device tree marks as reserved and the runtime part writes. Built in versions 0.13.1 to 0.15.0; the design is in the same document as D62 | Maintainer |
| D65 | A device whose node names a window for DMA has its queues and buffers there, or is not used. A `memory-region` goes first | Maintainer; which node goes first, and what is refused, is a default |
| D66 | A device's area may lie in a window that one entry of the tree's reservation block covers whole. Nothing else is given out of the reservation block | Maintainer |
| D67 | The three distributions also start on a QEMU 8.2.2 that is built here with a few lines more, whose virtio devices refuse addresses outside of one range. Its source is pinned by URL and SHA-256. Meson, Ninja, pkg-config and the headers of GLib and libfdt are allowed tools for it | Default |
| D68 | The disk for variables needs a pool of its own. The runtime part never uses a window | Maintainer |
| D69 | The Lean files are laid out as in every Lean project of the family: a directory for each unit, with `Spec`, `Impl`, `Refinement` and `Theorems` | Maintainer |
| D70 | A block of at most 4 KiB of loader data, boot services data or reserved memory comes from a region of 256 KiB, which is one block of the map. Cada's proved region heap finds room in it. There are at most eight regions, and they stay until boot services end | Default |
| D71 | SHA-256 is Odo's specification, round functions and proofs, in a unit of this project. The loops are in Lean here, and a message may come in pieces. D79 moves all but the loops into a library, and D80 leaves only the loop over the bytes | Default |
| D72 | A program's hash covers every byte of its file but the checksum, the entry for the signatures, and the signatures, which end the file. The loader gets zeros in the first two places and nothing of the third. The list of allowed hashes has the form of the variable `db` | Default |
| D73 | The list is in a page of the image, and an empty page means no Secure Boot. A page that is damaged allows nothing. A start with Secure Boot has a budget of its own, 113 million instructions until the first program, about 25 % above what it takes | Default |
| D74 | A signature is checked by one call, which takes the key, the signature and the message in the standard's inner form. It uses the linked functions of the core for SHA-256. NIST's test vectors come from the copy in Cloudflare's library for Go, by URL and SHA-256 | Default |
| D75 | A signed list is the file `\EFI\LEANBOOT\ALLOWED.DB`, on the first file system that has it, of at most 16 KiB. The page of the image gets the public key and the lowest number, so its own list starts at offset 64 and has at most 83 hashes. The budget with Secure Boot stays at 113 million instructions, now with a signed list, and it allows 490 accesses of device registers, about 25 % above what a start with a second disk takes | Default |
| D76 | A disk for variables starts with a mark and has two copies of the lasting variables, at 64 KiB and 576 KiB, each with a CRC-32 and a number that goes round. A copy has the words of the store, and is made and read with its calls. The disk needs a pool of its own of 128 KiB, in frames of 64 KiB, and its driver never uses the interrupt | Default |
| D77 | The firmware saves a changed lasting variable before `SetVariable` returns, and changes nothing if that fails. Reading at the start and each save have 5 seconds, and it looks at the disk every tenth of a millisecond and sleeps meanwhile. A `BootNext` that cannot be taken off the disk is not followed. A guest gets the 128 KiB for this work only if it has the disk | Default |
| D78 | While the operating system runs, each save starts the disk's device afresh and resets it afterwards, and is refused if the disk is not as the firmware left it. Only variables with the attributes non-volatile, boot services and runtime can change then, which is a changed promise of the store | Default |
| D79 | SHA-256 comes from Lean-sha256, a repository that Odo uses too. The loops for a message in pieces stay here | Maintainer, 28 December 2026; where it is cut is a default |
| D80 | SHA-256 works on a block in one step, with the 64 rounds written out, from Lean-sha256 0.3.0. The budget with Secure Boot goes from 113 to 70 million instructions, about 25 % above what it takes now | Maintainer, 28 December 2026; the budget is a default |
| D81 | CI holds each trusted C text to its form and to its instructions on the target, and refuses other code in the place of proved code. Two of the five texts are gone, and Lean's compiler drops what they hid | Maintainer, 29 December 2026. The form of the checks is a default |

## D2 — How a core is linked

The method is Cada's D11 and Odo's D2. A core's state is 64-bit words the caller owns. A
load and a store of one line each connect Lean to memory, and both take a proof that the
address is inside. The build links each core by itself, which fails if it needs anything
else, and an audit reads the form Lean turns into C and refuses any allocation or
reference count. D81 says how the loads and the store are checked.

## D7 — How "a limited amount of work" is stated

Lean proves that a function stops, not how long it takes. Cada bounds the steps of its
specifications and still owes a bound on the running code. Here every loop of a core is
one function, `LeanBoot.Core.loop`, given a largest number of rounds and the step to repeat,
which the compiler builds into it. Each round adds 1 to a count that is part of the core's
memory in the Lean model and costs no instruction in the compiled code. So the count covers
loops inside loops, and the promise `Core.Promise.bounded` is about it. An audit refuses a
core that recurses in any other way, so no loop escapes the count.

## D8 — Memory that a program allocates

Decided by the maintainer on 24 December 2026: choice A.

The brief says that a section is never both writable and executable. That covers programs
the firmware loads. It does not cover memory that a program asks for and fills with code
itself, and two programs in every boot chain do that. shim allocates memory, copies GRUB
into it and jumps there. GRUB carries its modules, which are code, in a section that is not
executable, and links them into memory it allocates.

| Choice | Effect |
|---|---|
| **A. Code memory only** (chosen) | Memory a program allocates as `EfiLoaderCode` or `EfiBootServicesCode` is writable and executable. All other memory is not executable. The firmware's own pages, and programs it loads, keep the strict rule |
| B. All memory programs allocate | Also covers old boot loaders that put code in data memory. Nearly all RAM is then executable |
| C. None | Strictest. A program would need `EFI_MEMORY_ATTRIBUTE_PROTOCOL` to run code it loaded. Ubuntu's report says some arm64 shims crash when that protocol is there |

Such memory becomes data again when it is given back. All three distributions
work with A.

## D14 — What the device tree reader answers

The firmware needs a dozen kinds of facts, all of which one pass finds. So the core has one
call that writes them all as records of eight words, and not one call for each question. It
decodes every property itself: Rust gets numbers, and the place of each node's name.

One promise is then kept in an empty way. `DeviceTree.Promise.values_inside` says that every
range of a property's value the reader hands out lies inside the tree. It hands out none. The
statement stays, for a reader that would.

## D16 — Page tables

The brief asks for 4 KiB granules. Mapping all RAM in single 4 KiB pages would take 2 MiB of
tables for each GiB of RAM, from memory that must be found before there is a memory map. With
entries of 1 GiB and 2 MiB where they fit, 64 tables inside the image are enough, and the
number does not grow with RAM. Changing the permissions of a program's pages in step 4 means
dividing a larger entry that is in use, by the architecture's break-before-make sequence. So
startup divides the entries at both ends of the image, and no later change touches an entry that
maps the running code. The tables are now 128, for the ends of programs. A
table that was needed once stays where it is, so changing a range again needs no other.

## D18 to D20 — How memory is kept

One table answers every question: a run says where its pages are, what they are for, whose they
are, and what was asked for. Runs that touch and are alike are joined, so free memory is never
in more pieces than it must be. There is no second record that could disagree with the map, and
nothing about memory is kept in the memory itself, where a program could overwrite it.

A block of the pool that is no small one (D70) therefore takes at least one page and one entry of the map, as in
U-Boot's pool. There is no header to corrupt.

A 64 KiB frame that holds memory of a kind the rule names holds nothing else. To free part of
such a frame would break that, so a program frees all it asked for, or nothing.

## D22 to D24 — Handles and programs

A handle is a counter's value and never an address, so a closed handle stays unknown for ever,
and a program cannot make the firmware follow a wild pointer by passing one. That is stronger
than Cada's generations, which wrap, and needs less: a table with one row for each protocol.

`ReinstallProtocolInterface` changes an interface while the handle stays open. Taking the
protocol away and putting it back would close a handle that has no other, so the table needs a
call for it. The list of promises did not have it. The promise now covers the new call in the
same way as the others, and none of the old statements is weaker.

A program is copied, relocated, and only then made executable, one part at a time, with the
caches cleaned. Pages between parts are zero and are data. What the loader decides is a plan of
copies and relocations, proved for any file; Rust carries the plan out.

## D25 and D26 — Time

A guest that waits sleeps until its next timer, so Odo's processors are free. The exception is an
event whose function has to be asked, of type `EVT_NOTIFY_WAIT`: while a program waits for one,
the function is called 100 times a second, because nothing else says when it would signal.

UEFI also names `TPL_HIGH_LEVEL` for functions, for the processor's own interrupts. The
firmware would then have to run a program's code with interrupts masked, for no program we know
of. A program can still raise its own level that far.

## D27 — Pointers

The page tables already say what each page is, so they answer whether a program's pointer can be
used. A range is accepted if every page of it is memory that may be read, or written if the call
writes, and if it is not the firmware's own data, where its state and page tables are. A bad
pointer gives a status and no fault. [`SERVICES.md`](SERVICES.md) lists it call by call. The
module is `rust/lean-boot/src/pointers.rs`, and no other code in the firmware turns a program's
address into a reference.

## D30 to D32 — Page tables

A core that only planned the mappings would leave the tables to Rust, and the promise that
nothing is both writable and executable would then be about a plan. So the core writes the
tables, and the promises are about what the processor finds when it walks them. They are a new
list, `Mapping.Promise`; none of the older lists changed.

One store is left out. When an entry that the processor may hold comes to name a table, Arm
wants the old one gone first, which takes instructions that Lean has no words for. The core
fills the new table and says which entry must name it. The Rust face stores that entry after
every call, refused ones too, and its proof counterpart is `carry`. Every other store only
changes the rights of an address, puts something where there was nothing, or takes something
away, and a flush after the call is enough.

The Rust that this replaces mapped a device if nothing else was mapped there. RAM that nobody may
map, a part of a page at the edge of RAM and the page below the firmware's stack are not mapped
either, so a device tree could have put a device there. The core refuses all three. Only the
guest itself was ever at stake.

The core keeps 1,536 words of its own beside the tables, 12 KiB. The firmware's parts, the ranges
of RAM and which entry names each table are in them.

## D33 — What devices state

A backend can put any number into its registers and its configuration: a disk of 2^64 sectors,
blocks of 3 bytes, a length that is too large. The brief has every decision on outside data made
by a proved core, and the promises about the queue say nothing of these numbers. So a second
small core decides which features are taken, how many blocks a disk has, whether a transfer is on
the disk, where each request goes on, and where in a pool a device's area lies. Its promises are
the new list `Devices.Promise`; none of the older lists changed. It also turns the bytes of a
terminal into keys. That part has a specification and a proof that the core agrees with it, and
no promise, because a wrong key harms nobody.

## D34 — Areas

A disk's area has a page for its queue and four buffers of 64 KiB, so four requests can be on
their way at once. Data is copied in and out, with a pool or without one. A program so never
shares its memory with a backend, which could change it after the firmware has looked. The console
has three pages and entropy has one.

An area is never given to anybody else, even if its device fails: only a finished reset says that
a backend has let go. A device whose pool or window is missing, too small or not usable RAM is left out, and
the debug console says so. It never falls back to ordinary RAM.

## D35 and D36 — Waiting

A program's call to read a disk returns when the disk is done. In that time no function of an
event may run, since it could call back into the firmware in the middle of its work. So interrupts
stay masked, `WFI` still wakes, and the firmware takes each interrupt from the controller itself.
Functions that became due run when the call ends, as after any other.

The time limit begins again whenever a device finishes something, so a slow disk can take long over
a large transfer. A device that was reset for its silence is tried again when the program resets it
through its protocol. For entropy each call tries.

## D37 — Console

Text is collected while an earlier part is on its way, and goes out as one buffer when the device
is idle or 1 KiB has come together. After a time-out nobody waits for the console again until it
takes something, so that a console that is stuck costs one second and not one for each string.
What is left is sent before boot services end and before a reset.

A console that sends keys with accents needs more than one byte for each. EDK II's terminal reads
UTF-8 there. Boot menus need ASCII and the keys that move the cursor, so this waits for somebody who
needs it.

## D38 — Lean 4.37.1

No promise changed, and no core or specification but for the name of one number: `given` is now a
word of Lean's own. Proofs were repaired where the new version no longer looks through a definition
by itself. The audit of axioms now reads every statement and proof itself. Lean's own function reads
a list that was stored when each file was compiled, and the audit should not have to trust that.
A project that is still on an older Lean cannot import these theorems, so Cada and Lean-gz can be
pinned only at a commit that is on this version.

## D39 — The checksum

A GPT needs CRC-32. Lean-gz proves one, but it is still on Lean 4.28.0, and this project cannot
import its theorems before it moves. The core here has 37 lines and works on one bit at a time. It
goes when Lean-gz can be pinned, and nothing outside its Rust face will notice.

## D40 and D41 — Which table

UEFI lets the second GPT be used when the first is not valid. A disk that once had a GPT and now
has a classic MBR can still have the old second table at its end, so the MBR goes before it. A table
that is well formed but holds a partition outside the disk, or two that overlap, is refused whole (D9),
and no other table of that disk is tried: the two would then disagree, and nobody could say which one
is meant.

Partitions and file systems are found before the first program starts, not by a driver that
`ConnectController` would run. What a program writes to a file system is seen at once, because each write makes
the firmware forget what it kept of that disk.

## D47 — Disks that change

A program writes a partition table in several calls, and between them the table is wrong. So a write
only marks its disk. A marked disk is looked at again when the program calls `FlushBlocks` on it or on
one of its partitions, when any program calls `ConnectController`, and when a program that was
started ends. Above `TPL_CALLBACK` it waits, because drivers may have to be called.

A partition that the new table has too, with the same number, place, size and signature, keeps its
handle. One that is gone loses its protocols, and so does a file system whose layout is another one.
Whoever uses them is asked to let go first, as `UninstallMultipleProtocolInterfaces` does. If somebody
does not, they stay as they are and the disk stays marked. Files that are open on a file system that
is gone can only be closed: everything else returns `EFI_MEDIA_CHANGED`. If the disk fails while it is
looked at, nothing goes and it stays marked.

EDK II does this work in drivers, and a program disconnects and connects the disk to have it done.
Here that also works, since the program ends with `ConnectController`.

## D42 to D44 — Files

A read goes to the device in as few requests as the chain allows: neighboring clusters are one read,
right into the program's buffer, in pieces of 64 KiB with four on their way (D34). Only the
allocation table and the ends of a read that fill no block go through the cache.

A volume with 512-byte sectors on a disk with 4,096-byte blocks is not what any tool makes for that
disk. Taking it would mean a second kind of number for every place on a disk. FAT also allows some
shapes that its own rules contradict, such as an allocation table too small for the clusters. Those are
refused when the volume is opened, so that no later step has to ask.

A copy of a directory keeps a listing whole while a program goes through it, and its names are found by
a core that looks at the copy only.

## D45 and D46 — What programs expect

Shim, GRUB and Linux are tested against EDK II, so its behavior is what they know: `Delete` closes the
file and warns, a position past the end fails on the next read, `..` above the root is an error, and
the free space of such a volume is 0. The collation protocol had an older GUID, with other codes
for languages. UEFI no longer has it, and EBBR does not ask for it.

## D48 — The part that stays

After boot services have ended, the operating system may use all memory but the runtime services' own,
and may move those to other addresses. So they are linked apart from the firmware, as a program that
finds its data by where it runs. The linker refuses an address in it, and a call that could panic. While boot
services run, each service goes on to the firmware's own function, which checks pointers. When they
end, those addresses are cleared and the part answers by itself. It takes 192 KiB of memory, 64 for code
and 128 for data, so that an operating system with pages of 64 KiB can keep the two apart. The table
of memory attributes says which is which.

`ConvertPointer` and the event of the new addresses exist for drivers of a program that stay in memory
after the start. No boot path we know of has one on a guest. If it is ever needed, the part has to keep a
list of events and call into the driver while the addresses change.

## D50 — Booting

A `BootNext` that fails goes on with `BootOrder`. The fallback program is tried on every file system
once the options are used up, which EDK II does too when it finds no options. An option whose path names a disk or a
partition stands for the fallback program there. A program that comes back, whatever its status, is
followed by the next thing to try, because nobody can be asked.

## D51 and D52 — What Linux taught

Linux's stub asks to be loaded at a multiple of 64 KiB and calls firmware that ignores it buggy, although it
then moves the kernel itself. The proved loader now says which alignment a program states.

Linux can keep something of its own in x18 while a runtime service runs, and Arm's rules leave the register
to the platform. Rust's own `memcpy` uses it, and Linux hung in 12 of 12 starts. With x18 kept free it
came up in 53 of 53. The compiled cores and all of our Rust are built without x18, and the runtime part has
its own `memcpy`. What Rust brings along already compiled still uses it in the boot services, where UEFI's
rule only says that a program must not count on it.

Rust 1.94.1 warns that the option for this will change. The gate reads the machine code of the part, so
a compiler that ignores the option is noticed.

## D53 — HII

The maintainer decided on 25 December 2026 to build them, rather than to leave them out as a third gap.
They make the image about 70 KB larger, and no boot path we know of uses them. Behavior and statuses follow EDK II where
UEFI leaves something open. Two things differ: a list that makes no sense is refused when it
comes, where EDK II stops the machine or reads on, and a string that has its place inside a block
of many can be changed.

## D55 — A proved core for HII packages

In version 0.8.0 checked Rust read the packages that programs give the HII database. That broke the rule
that Rust does not decide on outside data. The maintainer decided on 25 December 2026 to have
the reading proved, here and not in a project of its own. The promises gained the list `Hii.Promise`
for it, and no older promise changed.

The core says whether a list is taken, where each package, string, font and keyboard layout is, and what a
number stands for. Rust still builds packages, when a program adds or changes a string, and what it builds is
read by the core like any other. Fonts, forms, images and animations are kept as bytes, apart from the
size, style and name in a font package.

One answer needs more work than a pass over the bytes. A number can be "the same as" another
one, up to 65,535 times in a row. The core follows them all, so that a string is found however long the
way to it is, and gives up only on a circle.

## D56 to D60 — How step 8 tests

One job took 26 of its 30 minutes before this step, so its parts run side by side now. A last job named
`check` needs all of them, so one result still says whether everything passed.

The images are those that the distributions publish for clouds, as they are. QEMU writes to a layer above
them, which is thrown away. Debian's image is the `generic` one: `nocloud` stops at the first start and waits
for a key. Fedora also publishes an image with one unified kernel, without shim's usual way to GRUB. By hand it came to a login prompt
in one of five tries. In the others, and in three with more output, Linux had started, and where it told
why it stopped, it had given up waiting for its disk's partition, on an emulator that was busy. So it is not pinned.

QEMU's own virtio disk cannot lie. A backend by the vhost-user protocol owns the queue and the
configuration, and shares the guest's memory, as Odo's backends will share the pool. It is a script with Python's own
library, so no tool is added. It also records any address outside of the pool.

QEMU says how many instructions a plug-in or a debugger saw, not how many came before a place in our
code. The processor's performance counter does. The feature `counted` reads it at two places, and a small stub
starts it. The released image has neither.

## D65 and D66 — Windows

Odo confines devices by a restricted pool. Debian's and Fedora's kernels do not support one, so Odo describes a window for
them (its D27): the devices reach a part of RAM, and the kernel copies through a bounce buffer that it
puts there itself. A firmware that takes any RAM for its buffers does not start on such a machine.

The proved reader finds the windows, and says for each device what it names. It takes a window only where devices see it at
the processor's own addresses, since the firmware gives devices nothing but those. The proved core for devices
places an area in a window that is set aside, as in a pool. A window that is not set aside is ordinary memory, and
there the memory services give the area. They give the highest place below the window's end, so if that
is not inside, no place is. The proved core says whether it is.

What names a window in a way that makes no sense stops the start, and a window that is missing or
too small costs the device. Neither ends in ordinary RAM.

Linux's EFI stub removes the reservation block before the kernel starts. So the window is free memory for the kernel,
once boot services are over, and until then nothing that lives longer, such as the kernel itself, can be put there.

## D67 — A machine that refuses

QEMU's virtio devices over MMIO reach all of RAM. In the changed one each has an address space of its own with one
range in it. The script puts the lines into the released source at places that it finds by their text, and
stops if one is not there. So no code of QEMU's is in this repository. Only the machine and the devices of the tests are
built, which takes about a minute on four processors.

## D69 — One layout

A definition or statement goes to `Spec`, code that runs to `Impl`, what the proof of a linked call rests on to `Refinement`,
and every other proof to `Theorems`. A definition or a tactic that only proofs use stands beside them. The promises
span units, so they are a unit of their own, and stay in one file.

The tests run the specifications, so those stay runnable. What must not happen is that a specification is linked. The audit of
the compiled form follows each exported call, by what it runs and by what it is made of, and refuses all that is not in an
`Impl` file. The second part is needed because the compiler writes small definitions out where they are used.

## D70 — Small blocks

Up to version 0.10.5 every block of the pool was an entry of the map. With Secure Boot on, shim keeps hundreds of small ones,
and Fedora's filled the map. Now they share regions, and all three distributions stay below a twentieth of the map.

- **Cada's region heap, and not its slot pool,** which the plan had named as the first candidate. A slot pool has blocks of one size, and
  so would need one pool for each size. The heap has 512 sizes and is proved as a whole.
- **It keeps its books in the firmware's own words,** not beside the blocks. So a program that writes past a block can harm other
  blocks of the same kind, but not what the firmware remembers. Before, there was a gap up to the end of the page.
- **Which kinds.** Code keeps pages of its own, because they can be executed (D8). Reserved memory shares, although the 64 KiB
  rule names it, because Fedora's shim asks for all of its blocks as that kind, and each took 64 KiB. A region is a whole number of such frames, so the
  rule still holds. The other kinds are rare, and an operating system keeps their memory, so they take no more than they need.
- **A region is never given back.** It costs at most 2 MiB in all, until boot services end. If the map cannot give one,
  or all eight are full, the map serves the small block as before.
- **What is proved.** The memory services keep every promise that they kept before, with nothing changed in the statements. The theorem is about
  the linked calls of the map together with Cada's specification of its heap, and three more say that Cada's linked calls do
  what that specification says. Which allocator a call is for is a small core of its own. The order in which Rust calls the
  three is stated in `SmallBlocks/Spec.lean`, and 3,960 calls are compared with it.
- **How Cada comes in.** Lake checks out the one commit that `lakefile.toml` names, and Cargo takes the two crates from that checkout. The
  dependency gate holds the commit, the crates, and that the checkout is unchanged. `rust/cada` is a link to the
  checkout, because Cargo writes the whole path of a crate outside of its workspace into the image, which would then depend on where it is built. Cada's C is not compiled
  without the register x18, as ours is (D52). It runs only while boot services do, where nothing else uses that register.

## D71 — SHA-256

The specification of FIPS 180-4, the functions for a round and for the schedule, the tables, and what is proved of them are Odo's (D63).
Odo hashes one message that lies in one piece, and there Rust has the loops. Two things differ here:

- **The loops are in Lean,** because the rule here is that a core's loops go through the shared loop function. So the theorem is about the whole
  hash, padding included, and not only about the steps.
- **A message comes in pieces,** of any length and cut anywhere. What Secure Boot hashes of a program has gaps, and a signature needs hashes of
  several short parts. `Core.Sha256.hash_eq` says that the hash of the pieces is the hash of all of them together.

The core is three calls that work in 32 words of the caller, so several messages can be open at a time. The standard has no hash
for 2^61 bytes or more, and the specification here gives one with the length modulo 2^64 bits. Nothing that is hashed can be so long.

It took 79 instructions a byte. D80 changes how a block is worked on, and it takes 38.

## D72 — What is hashed of a program, and the list of hashes

- **The rule is Microsoft's, for files whose sections follow each other.** Microsoft's document hashes the headers, then each section in the order of its place, then
  what follows them. In a file without gaps that is the whole file but the three places that signing changes. In a file with a gap between
  sections it leaves the gap out, and here the gap is hashed too. Then the hash is not the one that other tools compute, and
  such a program is refused unless the list has the hash that the script for the list computes. No byte is left out silently. A scan of
  the 22 boot programs on the three pinned images found no gap, and the rule gave the hash that is in each one's signature.
- **Signatures end the file.** If the entry names a range that does not end the file, or one inside the headers, the program is refused.
- **What is not hashed never reaches the loader.** It gets the file up to the signatures, with zeros for the checksum and for the entry. So the theorem
  needs nothing about the loader: with one message there is one file, and any loader does the same with it (`Core.Authenticode.loads_same`).
- **The list is a signature list of UEFI** (section 32.4.1) with SHA-256 hashes: 28 bytes of header, and 48 for each hash. The variable `db` has to show it
  in that form anyway, so there is one form and no conversion. Bytes in another form allow nothing.
- **The list is searched from its start,** 60 instructions for each hash. Beside the 77 million for the hash of a boot loader that is nothing, so it need not be sorted.

The assumption that stays is that nobody finds two messages with one SHA-256 hash. It is not in a theorem: the promise speaks of the message.

## D73 — The list in the image

One page of the image holds the list. It starts at a multiple of 4,096 bytes of the file:

| Offset | Size | What |
|---|---|---|
| 0 | 16 | `lean-boot allows`, by which the script finds the page |
| 16 | 8 | the size of the list in bytes, little-endian, or 0 for no Secure Boot |
| 24 | 8 | the lowest number of a signed list, or 0 (D75) |
| 32 | 32 | the public key for signed lists, or 0 for none (D75) |
| 64 | up to 4,032 | the list, as D72 describes it, with at most 83 hashes |

- **The released image has an empty page,** and starts every program. `check_image.py` holds that.
- **A page that makes no sense allows nothing.** That is a size that does not fit, or a list in another form.
- **The page is among the constants,** so the firmware's own page tables make it read-only. That guards against mistakes, not against a program that runs at the
  firmware's privilege.
- **The check is in the one function that loads programs,** so the boot manager and `LoadImage` both come through it. A file that a program has in memory is
  copied first. The bytes that are not hashed are made zeros in the copy, and the caller's file stays as it is.
- **The hash of a refused program is on the debug console,** so it can be put on the list.
- **`SecureBoot`, `SetupMode`, `PK`, `KEK`, `db`, `dbx`, `dbt` and `dbr` can never be set,** whether Secure Boot is on or not. shim believes `SecureBoot`.

"prohibited by secure boot policy" on the consoles of Debian and Ubuntu is a message of GRUB, whose programs hold that text. It refuses something there and
goes on to start Linux. The firmware refuses nothing in those starts.

## D74 — Signatures

The parameter set is SLH-DSA-SHA2-128s of FIPS 205 (D62). `SlhDsa/Spec.lean` follows the standard's algorithms for verifying, and its docstrings
give their numbers.

- **One call answers for the whole signature.** So the theorem says what the standard's algorithm 20 says, for every key, signature and message, and Rust has no
  part in it. The core works in 128 words of the caller.
- **The message comes in the standard's inner form,** right after the signature. A message that is signed as it is, without a context, has two zeros in front there.
  Whoever calls the core must check them, since a signature for another use may be good and have something else there. The script writes them.
- **The core for SHA-256 is linked once.** This core calls its functions `place`, `compress` and `finish`, and its proof uses what is proved of them. The build still links each core
  alone and looks for anything else that it refers to. For this one it adds the core for SHA-256, and nothing more.
- **The first block of a hash is worked out once.** Each hash of a tree starts with the public seed and zeros, 64 bytes, so the hash value after them is kept. That saves about half of the work.
- **The script that signs is in Python's standard library alone.** `scripts/slh_dsa.py` makes a key and signs a file, in a few seconds. It takes the 16 random bytes that the standard
  recommends for each signature. It is not hardened against somebody who watches the owner's machine while it signs.
- **NIST's vectors are checked in CI,** in a part of its own. They are those of NIST's validation program, which publishes them in a repository. Cloudflare's library circl has a copy, which
  Go's module proxy serves by version, so the file does not change. None of its code is used. Of the vectors, 10 are for keys, 52 for signing and 42 for verifying. Twelve of the last
  have a signature of another size, which only the script can be asked about.

That nobody can sign without the key is an assumption about SLH-DSA, and no theorem.

## D75 — The signed list

The file `\EFI\LEANBOOT\ALLOWED.DB` has a signature in front, and everything after it is the message that is signed:

| Offset | Size | What |
|---|---|---|
| 0 | 7,856 | the signature (D74) |
| 7,856 | 2 | zeros, by which FIPS 205 says that a message is signed as it is and without a context |
| 7,858 | 14 | `lean-boot list`, so that a signature for something else is not one for a list |
| 7,872 | 8 | the number of the list, little-endian |
| 7,880 | up to 8,504 | the list in UEFI's format, as D72 describes it, with at most 176 hashes |

- **The promise is about the whole decision.** `SecureBoot.DecisionPromise` says that a program may start exactly if the image's list has its hash, or a file that counts has it, and what
  counting means: the size, the signature over every byte after it, the mark and the number. `decision_safe` proves it of the three linked calls that the firmware makes. A new
  core looks at the size, the mark and the number.
- **The firmware looks once,** after it has found the disks and before anything starts. It takes the first file system that has the file. If that one does not count, no other is
  tried, so there is one signature to check at most. The debug console says what came of it.
- **The file is read into memory of the firmware's own,** which no program can name to a service, and is checked and used there. A disk that changes it later changes nothing.
- **The form is looked at first,** since that is cheap and a signature takes 6 million instructions. A list with too low a number is refused before its signature is looked at.
- **An image without a key does not look for the file,** and neither does one without Secure Boot. The key is 32 zeros then.
- **An image can allow nothing by itself.** With a key and an empty list, only signed lists say what starts. The test of the three distributions has one such image for all of them.
- **`db` holds both lists,** one after the other, as UEFI has it.
- **`secure_boot.py` has two commands now,** `image` and `list`. The second checks its own signature before it writes the file.
- **The budget.** The test with Secure Boot has its list on a second disk. Finding that disk and reading it takes 108 of the accesses. Without Secure Boot the budget is as it was (D61).

## D76 — The disk for variables

[`PLATFORM_CONTRACT.md`](PLATFORM_CONTRACT.md), section 11, has the format and what the disk needs.

- **The mark comes first.** It is one small write, flushed before any copy is. With only the copies on the disk, a power cut in the very first
  save would leave a disk that is neither blank nor good, and the firmware would take it for somebody else's and never use it again.
- **A copy is a store.** Its words are those that the store has in memory, so it is made and read with the calls of the store, and what the store promises holds for what
  comes from a disk. The firmware makes a copy by writing each lasting variable into a second, empty store.
- **A copy counts only if it is exactly what the firmware writes,** down to the zeros that fill up a word. So there is one way to read each copy.
- **Variables from a disk are written into the store one by one,** and only those that last. A disk can bring in nothing that a program could not have set.
- **Numbers go round.** The newer of two copies is the one whose number comes after the other's, modulo 2^64. So there is always a next number, whatever is on the disk.
- **A save goes to the place that was not read.** If neither copy is good, it goes to the first with the number 1.
- **Lasting variables** are those with exactly the attributes non-volatile, boot services and run time, with a name of whole letters and with data. Without Secure Boot those without run time last too.
  With it they do not, because shim keeps settings there that weaken it, and a disk is easier to change than the memory of a start.
- **The promises say nothing about Rust or the device.** That the mark, the writes and the flushes come in this order is for review and tests, as is what a cut write leaves: `cut_keeps` holds if the
  checksum shows that the copy is damaged. Random damage passes a CRC-32 once in 2^32 times.
- **The driver waits by looking,** at the start and at run time, and never takes the interrupt. At run time there is no other way, and one driver is simpler than two. So a save is an
  exception to the rule never to spin, and lasts 5 seconds at most.

## D77 — Using the disk for variables

- **Reading the tree.** The proved reader has a new kind of finding, for a virtio device whose `status` is `reserved`. Every other reserved node is passed over as before. That a pool has whole
  frames and enough of them is the answer of a core. That no other virtio device names it is checked in Rust, over what the reader found.
- **One driver.** It is the driver of the other disks with a smaller area, for one request at a time, and without the interrupt.
- **It sleeps while boot services run.** D76 allows it to spin. Until `ExitBootServices` there is a timer, so it need not.
- **What is saved.** `SetVariable` keeps the store as it was, makes the change, and compares the lasting variables of the two. If they are the same, nothing is written. If a save fails, the old
  store comes back and the caller gets `EFI_DEVICE_ERROR`. The disk may have the new variables all the same, if it was only late.
- **After 5 seconds without an answer** the disk is reset and not used again until the next start. Later changes of lasting variables fail at once. Others work.
- **The firmware's own variables** are taken away after reading and set anew, so nothing on the disk can pass for them. If they have no room beside those of the disk, the guest
  starts without the disk's. Nothing is written to it then.
- **The disk is hidden from programs.** It has no handle and no protocol. Boot programs save variables by `SetVariable` only.
- **Memory.** A copy of the store and room to build one take 128 KiB. They are allocated when a disk is found to be fit, so that the image does not grow (D61).
- **The firmware now writes to a disk.** By D13 it never does so to a disk that a program can see, and that stays.

## D78 — Saving while the operating system runs

- **The store's promise has changed.** It said that nothing changes once boot services have ended. It says now that only a variable that lasts and is for run time can change: one that has exactly
  those attributes before and after. Everything else gives `EFI_WRITE_PROTECTED`, and a variable that is hidden by then is not told of. Without a disk the call is unsupported, as before.
- **The device is started for each save and reset afterwards.** Hibernation, or a second system started with `kexec`, leaves the runtime part with old memory and a device that knows nothing of it, or the
  other way round. A device that is always off between saves has no state that could be wrong. The price is about 30 more accesses of registers for each save. Nobody saves often.
- **The disk has to be as it was.** Before a save the part reads the mark and the first words of both copies. If they are not those that it knows, somebody else has saved, and writing would lose that. So
  it refuses, and `SetVariable` fails until the next start.
- **One try.** After a failed save the disk is not asked again until the next start. So a disk that does not answer costs an operating system 5 seconds once.
- **It waits by looking,** as D76 says, with `YIELD` between two looks. This is the one exception to the rule to wait with `WFI`.
- **The registers in the memory map.** The proved map covers RAM and nothing else. So Rust adds one entry, `EfiMemoryMappedIO`, for the frame of 64 KiB with the registers.
- **Memory.** The pool and the 128 KiB for the work become `EfiRuntimeServicesData`. The operating system loses them for good, and only in a guest that has the disk.
- **One driver.** The drivers for virtio devices are a crate of their own, `lean-boot-virtio`, which the firmware and the runtime part both use.

## D79 — SHA-256 from a repository of its own

Odo and lean-boot each had a copy of the same specification, the same functions on pairs of words and the same proofs of them. All of that is now in
[Lean-sha256](https://github.com/swva-technologies/lean-sha256), at the one commit that `lakefile.toml` and the dependency gate name.

- **The loops stay here.** They work in the memory of this project's cores, go through its shared loop function, and take a message in pieces, which Odo does not need.
  So the unit `Sha256` still has all four files, with what `progress`, the loops and their proof are about.
- **Lake fetches the library, and Lean inlines its functions** into the core here. None of its Rust or C is used, so the build links the same objects as before. The
  audit of the compiled code reads the inlined code.
- **`round` and `expand` had a copy each that was not inlined,** one line that names the library's function. Without them the core would have held each several times over. D80 took them out.
- **No statement of a promise changed,** and neither did a byte of the image but its version number. Measured on 0.13.0, before row 11.1 was merged: with its version number put back, the image was the same.

## D80 — A block in one step

The maintainer asked for a faster SHA-256 that is still proved, without the processor's own instructions for it. Lean-sha256 0.3.0 has one: `Core.compress` takes the hash
value and the 16 words of a block and gives the next hash value, with the 64 rounds written out. `Refinement.compress_eq_spec` there says that this is the standard's function.

- **What was slow** was memory. Each of the 32 steps of the old loop read and wrote the working variables and the schedule in the caller's words, with an index to work out each
  time. Now a block is read once, all the work is in registers and on the stack, and the hash value is written once. The C compiler finds the registers. No assembly is added.
- **The unit has less in it.** The loop over the rounds is gone, with `step`, `ready`, `settle`, the copies of `round` and `expand`, and their proofs. Words 13 to 16 are not used any more. The three
  calls keep the 32 words, so nothing changes for who calls them.
- **The proved numbers of rounds are lower,** because they count the rounds of the shared loop function and a block has none now. That is no measure of how much faster it is. A round of the loop over a
  message does one block at most, which is straight code of a fixed length.
- **It costs code.** The core for SHA-256 is 8,480 bytes of machine code, where it was 2,036 with its constants.
- **The budget with Secure Boot** (D73) had to follow. With 113 million, a firmware that hashes each program twice would have been within it, and the gate has to notice that. The other budgets stay.
- **No statement of a promise changed.**

## D81 — Less C to trust

A core has loads and stores whose code is a line of C, by `extern`. Nothing proves that the C does what the Lean definition beside it says. There were five such texts, and
a review found that no check read them: a store that cut its place to 32 bits passed the audits and all comparisons with the specifications. It
also found that `implemented_by` passed the audits. With it Lean runs one function, and the proofs are about another. No code here had one. The methods are those of Lean-gz and Cada.

- **Two texts are gone.** One hid the count of rounds and one let go of the input. Now a memory holds a statement that says which count it has, and
  an input is an address with a statement that says which bytes are there. Lean's compiler drops statements and proofs, so nothing is left to hide. The other three
  are two loads and a store. They stay: inputs differ in size, and a store changes memory in place.
- **What could now be forged.** A core that made an input of its own, or gave a memory another count, would compile to nothing that shows it. So `LeanBootAudit/Compiled.lean` also reads the Lean
  code of each core. It refuses one that makes or opens a memory or an input, or looks at an address, but by the few definitions that say in the model what they do.
- **The form of each text** is in the same audit, with which arguments it borrows, for the three here and the three of Cada that are linked. Any other `extern` is refused, and so is
  `implemented_by`, here and in the two libraries.
- **The instructions of each text** are in `scripts/check_memory.py`. It compiles each alone for the target, twice: as a core is compiled, where it has to be the one load or
  store, and without the optimizer, which can hide that a text reads past a variable.
- **What is still trusted:** that the two lists say what the Lean definitions mean, and that the compiler does the same where it writes a text out in a core.
- **An input is a `uint64_t` in the C of the linked calls,** where it was a pointer. The register and what is in it are the same.
- **No statement of a promise changed.**

## Open points that need no answer now

- **When Odo gets a row for the disk that keeps variables** (gap G9 of the platform contract).

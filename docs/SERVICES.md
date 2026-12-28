<!-- SPDX-License-Identifier: MIT -->
# Services and protocols

Every UEFI service, and every protocol EBBR names or a boot loader is likely to ask for.
The first release follows UEFI 2.11, reduced to EBBR 2.4.0 (11 March 2026, the latest
release when this was written on 24 December 2026).

- **Yes**: implemented. The number is the plan's step. All of them are built.
- **Unsupported**: the function exists and returns `EFI_UNSUPPORTED`, or the other error
  named.
- **Absent**: the protocol is not installed, so a search for it finds nothing.

## Boot services

UEFI requires every function pointer to be valid, so none is absent.

| Service | State | Notes |
|---|---|---|
| `RaiseTPL`, `RestoreTPL` | Yes, 4 | raising to a lower level, or restoring to a higher one, changes nothing |
| `AllocatePages`, `FreePages` | Yes, 3 | runtime, reserved and NVS types are rounded to 64 KiB and freed only as a whole; page 0 is never given out. Types 7, 8 and 11 to `0x6fffffff` are refused |
| `GetMemoryMap` | Yes, 3 | descriptors of 40 bytes, version 1. A buffer that is too small is left alone |
| `AllocatePool`, `FreePool` | Yes, 3 | a block of more than 4 KiB, or of another type than 0, 2 and 4, has pages of its own (D19). The others share pages with blocks of their type, and start at multiples of 64 bytes (D70). Of these and of pages, only types 1 and 3, code, can be executed (D8) |
| `CreateEvent`, `CreateEventEx`, `CloseEvent` | Yes, 4 | at most 128 events. A function runs at `TPL_CALLBACK` or `TPL_NOTIFY`; any other level is refused (D26) |
| `SetTimer`, `SignalEvent`, `CheckEvent` | Yes, 4 | a period of 0 is 10 ms |
| `WaitForEvent` | Yes, 4 | sleeps with `WFI`. A function of the type `EVT_NOTIFY_WAIT` is called 100 times a second (D25) |
| `InstallProtocolInterface`, `ReinstallProtocolInterface`, `UninstallProtocolInterface` | Yes, 4 | at most 512 protocols on all handles together |
| `InstallMultipleProtocolInterfaces`, `UninstallMultipleProtocolInterfaces` | Yes, 4 | variadic in C, so entered through a few lines of assembly. At most 32 protocols in one call. The second takes all of them or none, and nothing goes before it is sure that all can |
| `HandleProtocol`, `OpenProtocol`, `CloseProtocol`, `OpenProtocolInformation` | Yes, 4 | at most 256 uses are kept. Those that are in nobody's way are kept only while there is room |
| `ProtocolsPerHandle`, `LocateHandle`, `LocateHandleBuffer`, `LocateProtocol`, `LocateDevicePath`, `RegisterProtocolNotify` | Yes, 4 | at most 32 registrations. Handles that have the protocol already are the first news, as in EDK II. At most 256 handles can wait as news; past that, installing a protocol that somebody waits for gives `EFI_OUT_OF_RESOURCES`. A device path is at most 4,096 bytes |
| `ConnectController`, `DisconnectController` | Yes, 4 | works for drivers a program installed; EBBR drops the override protocols, so the order is the caller's list and then the drivers' versions. The list names the handles with the drivers' binding protocols, as UEFI says, not their programs. At most 32 drivers, and children 8 levels deep. Disks that were written to are looked at again first (D47) |
| `InstallConfigurationTable` | Yes, 4 | at most 32 tables |
| `LoadImage`, `StartImage`, `Exit`, `UnloadImage` | Yes, 4 | at most 16 programs at a time. `StartImage` connects drivers to the handles that the program made or changed, and disks that it wrote to are looked at again (D47). From memory, or without bytes from a device path: from a file system of the firmware's, and if that has no such file, through a program's `EFI_LOAD_FILE2_PROTOCOL`, unless it is a boot option, or `EFI_LOAD_FILE_PROTOCOL`. With Secure Boot, a program that is not on the list gives `EFI_ACCESS_DENIED`, and nothing is loaded |
| `ExitBootServices` | Yes, 4 | see below |
| `Stall`, `SetWatchdogTimer` | Yes, 4 | the watchdog resets the guest; the boot manager sets it to 5 minutes |
| `CalculateCrc32`, `CopyMem`, `SetMem` | Yes, 4 | the last two have no status, so with a bad range they do nothing and say so on the debug console |
| `GetNextMonotonicCount` | Returns `EFI_DEVICE_ERROR` | it needs storage that survives a restart; EBBR names this error and forbids `EFI_UNSUPPORTED` |

**`ExitBootServices`.** The map key is checked first. A stale key returns
`EFI_INVALID_PARAMETER`, runs no notification function and changes nothing. With the
current key, the `BEFORE_EXIT_BOOT_SERVICES` group is notified, and the key is checked again,
because those functions may still allocate. If it went stale, the call fails there; what
the notification functions did stays done. Then the timer stops, `EXIT_BOOT_SERVICES` is
notified, the devices are reset and boot services end. After that every service returns
`EFI_UNSUPPORTED`, and the system table names neither the boot services nor a console. If the
program returns or calls `Exit` then, the firmware says so and powers the guest off.

**When memory runs out.** The map has room for 1,024 entries. A call that would need one more
returns `EFI_OUT_OF_RESOURCES` and changes nothing. That can be `FreePages`. Pages of one type
that touch are one entry, even if several calls gave them out, so freeing what one of those calls
gave out can split the entry. Small blocks share up to eight entries (D70). One
that fits a region that is there leaves the map and its key as they are. `FreePool` never needs room. If `UnloadImage` finds no room, the
program is over but still loaded, and can be unloaded later.

**The group `MEMORY_MAP_CHANGE`** is signaled at the end of every service that changed the map.
UEFI forbids its functions to allocate or free memory. One that does is called again and again.

## Runtime services

These are in a small program of its own, in memory that stays for the operating system (D48).

| Service | Before `ExitBootServices` | After | Notes |
|---|---|---|---|
| `GetTime`, `SetTime` | Yes, 7, if there is a clock; else unsupported | Unsupported | seconds, from 1970 to 2106. The time zone is only given back. Afterwards the clock is the operating system's, by EBBR |
| `GetWakeupTime`, `SetWakeupTime` | Unsupported | Unsupported | no wake-up device |
| `SetVirtualAddressMap` | Unsupported | Yes, 7 | once. A map that does not hold all of the runtime part, or the registers and the memory for the disk that keeps variables, gives `EFI_NO_MAPPING`, and nothing changes |
| `ConvertPointer` | Unsupported | Unsupported | only a program's own runtime driver calls it, while the addresses change. Such a driver is not told of that here, so none can go on after it (D48) |
| `GetVariable`, `GetNextVariableName`, `QueryVariableInfo` | Yes, 7 | Yes, 7 | afterwards only variables marked for run time |
| `SetVariable` | Yes, 7 | Yes, 11, if the guest has the disk for variables; else unsupported | 64 KiB for all, names among them, and 32 KiB for one (D11). Lost at power-off and at restart, unless the guest has the disk of section 11 of the [contract](PLATFORM_CONTRACT.md). Then a change of a lasting variable is on the disk before the call returns, and if it cannot be saved within 5 seconds, the call gives `EFI_DEVICE_ERROR` and changes nothing (D77). Afterwards only variables with exactly the attributes non-volatile, boot services and runtime can change, and everything else gives `EFI_WRITE_PROTECTED` (D78) |
| `ResetSystem` | Yes, 4 | Yes, 7 | PSCI; every reset is a cold one. Before `ExitBootServices` the group `RESET_SYSTEM` is notified first, but not when the watchdog resets |
| `GetNextHighMonotonicCount` | Unsupported | Unsupported | goes with the counter above |
| `UpdateCapsule`, `QueryCapsuleCapabilities` | Unsupported | Unsupported | Odo replaces the firmware's image file, which EBBR calls an out-of-band update |

`EFI_RT_PROPERTIES_TABLE` states `RuntimeServicesSupported = 0x24b0`: reading variables,
their sizes, setting the addresses and reset. With the disk for variables it is `0x24f0`, which adds `SetVariable`.

**Variables with a special meaning.** `BootNext`, `BootOrder`, `Boot####` and `BootCurrent`
work as UEFI says; `BootNext` is deleted before its option starts, also on the disk that keeps it. If that fails, its option is not started. `OsIndicationsSupported` is
0, so `OsIndications` is accepted and has no effect. Authenticated writes are unsupported.

**Secure Boot** is on if the image has a list of programs (D73). Then `SecureBoot` is 1, `SetupMode` is 0, and `db` holds the list, as SHA-256 hashes. If a signed list from a disk counts (D75), `db`
holds it too, after the first.
Otherwise the three are absent. `SetVariable` always gives `EFI_WRITE_PROTECTED` for them and for `PK`, `KEK`, `dbx`, `dbt` and `dbr`. It differs from the
Secure Boot of UEFI, which EBBR wants whole if it is there:

- Only hashes allow a program. No certificate and no signature of a program is looked at.
- `PK`, `KEK` and `dbx` are absent, and nobody can change the lists with a variable. A new list is a new image, or a file that the owner has signed.
- A refused program gets no handle: `LoadImage` gives `EFI_ACCESS_DENIED`, never `EFI_SECURITY_VIOLATION`. There is no `EFI_IMAGE_EXECUTION_INFO_TABLE`.
- `AuditMode`, `DeployedMode`, `SignatureSupport`, `VendorKeys` and the variables with defaults are absent.

## Protocols the firmware installs

| Protocol | State | Notes |
|---|---|---|
| `EFI_LOADED_IMAGE_PROTOCOL`, `EFI_LOADED_IMAGE_DEVICE_PATH_PROTOCOL` | Yes, 4 | on each image |
| `EFI_DEVICE_PATH_PROTOCOL` | Yes, 5 | on each device and partition. A virtio device's path is one node, `VenHw` with EDK II's GUID for them and the address of its registers |
| `EFI_DEVICE_PATH_UTILITIES_PROTOCOL` | Yes, 5 | a path is at most 4,096 bytes long |
| `EFI_DEVICE_PATH_TO_TEXT_PROTOCOL` | Yes, 5 | required by EBBR. Nodes that a guest here can have get their own text, and all others UEFI's general form |
| `EFI_SIMPLE_TEXT_OUTPUT_PROTOCOL` | Yes, 5 | UTF-8 and terminal control sequences on the virtio console, or on the debug console if there is none. One mode of 80 columns and 25 rows |
| `EFI_SIMPLE_TEXT_INPUT_PROTOCOL`, `EFI_SIMPLE_TEXT_INPUT_EX_PROTOCOL` | Yes, 5 | both required by EBBR. ASCII, and the keys that have a scan code. A terminal does not tell of keys that are held down. 64 keys can wait, and 8 functions can be told of keys |
| `EFI_BLOCK_IO_PROTOCOL` | Yes, 5 | on disks and partitions. Writes are passed on, since a boot loader may update its own state; the firmware itself writes only to the disk for its variables, which has no such protocol. `FlushBlocks` has a disk that was written to looked at again (D47) |
| `EFI_RNG_PROTOCOL` | Yes, 5 | if there is an entropy device. One algorithm, `EFI_RNG_ALGORITHM_RAW` |
| `EFI_SIMPLE_FILE_SYSTEM_PROTOCOL`, `EFI_FILE_PROTOCOL` | Yes, 6 | FAT12, FAT16, FAT32; read-only, so opening to write and writing return `EFI_WRITE_PROTECTED`, and `Delete` closes the file with `EFI_WARN_DELETE_FAILURE`. Revision 1, without the calls that do not wait. At most 64 files open at a time, and paths of 255 characters from the root on (D42, D45) |
| `EFI_UNICODE_COLLATION_PROTOCOL` | Yes, 6 | required by EBBR. English, with the letters of Latin-1, and strings of at most 1,024 characters. Only under the GUID of the second protocol, which has the same functions (D46) |
| `EFI_HII_DATABASE_PROTOCOL`, `EFI_HII_STRING_PROTOCOL` | Yes, 7 | required by EBBR "by EFI shell and for compliance testing". No boot loader we know of needs them (D53). At most 64 lists of packages, and 32 functions that hear of changes. Forms, images and animations are kept and given back, and not read |
| `EFI_MEMORY_ATTRIBUTE_PROTOCOL` | Absent | not in EBBR 2.4.0, though its next draft asks for it from firmware that enforces W^X. Some released arm64 shims crash when it is there ([Ubuntu bug 2037137](https://bugs.launchpad.net/bugs/2037137)). Decided with D8 |
| `EFI_SIMPLE_NETWORK_PROTOCOL`, HTTP and PXE boot | Absent | network boot is out of scope. **Known gap**: EBBR requires the first on a platform with a network device, which an Odo guest may have |
| `EFI_LOAD_FILE_PROTOCOL`, `EFI_LOAD_FILE2_PROTOCOL` | Absent | the firmware uses the first if a program installs it. GRUB and Linux use the second between themselves |
| `EFI_DISK_IO_PROTOCOL` | Absent | not required by EBBR |
| `EFI_DECOMPRESS_PROTOCOL` | Absent | not required by EBBR; compressed kernels unpack themselves |
| `EFI_GRAPHICS_OUTPUT_PROTOCOL` | Absent | no graphics |
| `EFI_TCG2_PROTOCOL` | Absent | no TPM. shim's fallback program restarts the machine after adding boot entries only when there is a TPM, and without a disk for them variables would be lost in that restart |
| Security, HII form, driver override, PCI, USB, SCSI and NVMe protocols | Absent | no such device, or not required by EBBR |

## Configuration tables

| Table | State |
|---|---|
| Device tree | Yes, 4: an unchanged copy, in `EfiACPIReclaimMemory` |
| `EFI_RT_PROPERTIES_TABLE` | Yes, 7 |
| `EFI_MEMORY_ATTRIBUTES_TABLE` | Yes, 7: lets the operating system keep runtime code and data apart |
| `EFI_CONFORMANCE_PROFILE_TABLE` | Absent. Listing EBBR's profile claims full conformance, which the known gaps here rule out |
| ACPI, SMBIOS, ESRT | Absent. EBBR forbids ACPI beside a device tree, and asks for ESRT only with capsules |

## Disks and programs

| What | State |
|---|---|
| GPT | Yes, 6: at most 1,024 entries of 128 to 512 bytes. The second table is used only if the first is damaged and there is no classic MBR (D40) |
| MBR | Yes, 6: the four primary partitions. Partitions inside an extended one are not found |
| El Torito (optical images) | **Known gap**: EBBR requires it, and it is out of scope for now |
| Partitions and file systems | Yes, 6: found at the start, and again after a program has written to the disk (D47); at most 64 and 16 on all disks together (D41, D42). A disk without a table can be one volume |
| FAT | Yes, 6: FAT12, FAT16 and FAT32 whose sectors are as large as the disk's blocks (D43) |
| FAT names | Yes, 6: long names, and short ones |
| Programs | PE32+ for AArch64 with 4 KiB or larger section alignment. A file with code and writable data in one page is refused |

What real files look like, read on 24 December 2026: in Ubuntu 24.04's shim 15.8, its GRUB
2.12 and its 7.0.0-56 kernel for arm64, all sections are 4 KiB-aligned and none is both
writable and executable. The proved loader accepts Ubuntu's shim 15.8, its GRUB 2.12, the four
other programs beside them, and the 6.8.0-31 kernel. It also accepts all 23 arm64 UEFI programs
read from the packages of Debian 12 and 13: shim 16.1 with its two helpers, GRUB 2.06 and 2.12
in four forms each, systemd-boot 252 and 257 with its stubs, and the kernels 6.1.0-50 and
6.12.117, plain and for clouds. The programs that Debian 13, Ubuntu 24.04 and Fedora 45 start from their
cloud images are loaded in every run of `scripts/distributions.py`, up to the login prompt.

## What is started, and in which order

1. `BootNext`, if it is set. It is deleted first, so it counts once.
2. The options that `BootOrder` names.
3. `\EFI\BOOT\BOOTAA64.EFI` on each file system, in the order in which they were found.

An option that is missing, damaged, not active or not of the category for booting is passed over, and
so is one whose file is missing or no program, or not on a list of Secure Boot. A program that comes back is followed by the next thing
to try. The debug console says each time what happened. When nothing is left, the firmware powers the
guest off (D12). While a program of this list runs, `BootCurrent` holds its option's number, and the
watchdog is set to five minutes.

The device path of an option can be whole, or begin with a partition or with a file. A partition is
found by its number and signature on any disk, and a file on every file system in turn. A path that ends with a disk
or a partition stands for the fallback program there. The program gets a copy of the option's
bytes for it.

## What is checked of a program's pointers

Every service checks each pointer it uses, before it changes anything. A pointer that fails
gives `EFI_INVALID_PARAMETER`, unless the table says otherwise. The checks have names:

- **Read**: the whole range is mapped as memory that can be read, it does not start at 0, and it
  is not the firmware's own data. A pointer need not be aligned.
- **Write**: the same, and the memory can be written. So the constants and the code of a program
  are refused.
- **Code**: a multiple of 4, in memory that can be executed.
- **Open**: a handle that the firmware gave out and that still has a protocol.
- **Known**: an event, or a key for new handles, that the firmware gave out and that is not
  closed.

What no check here can see: that the memory is the program's own, that a function does what its
type says, and that an interface is what its GUID says. The firmware keeps interfaces and contexts
as numbers and never follows them, but for the protocols the table names.

| Call | Checked |
|---|---|
| `RaiseTPL`, `RestoreTPL`, `Stall`, `SetTimer` | no pointers. The event is known |
| `AllocatePages` | the place of the address: read, for the modes that use it, and write |
| `FreePages`, `FreePool` | the address is no pointer to follow. The memory map says whether it was given out |
| `GetMemoryMap` | size: read and write. Descriptor size: write. Key and version: write, if not 0. Buffer: write for the size of the map, and only if it is large enough |
| `AllocatePool` | the place: write |
| `CreateEvent`, `CreateEventEx` | the place: write. The group: read. The function: code, for the two types that have one. The context is passed on as it is |
| `WaitForEvent` | the list: read, one entry at a time. The index: write, if not 0. Each event is known |
| `SignalEvent`, `CloseEvent`, `CheckEvent` | the event is known |
| `InstallProtocolInterface` | GUID: read. The handle's place: read and write. A handle that is not 0: open |
| `ReinstallProtocolInterface`, `UninstallProtocolInterface` | GUID: read. The handle is open. The interface is compared with the one that is installed, or `EFI_NOT_FOUND` |
| The two calls that take a list | each entry and each GUID: read, up to the zero. The handle as above. `EFI_DEVICE_PATH_PROTOCOL`: the path is read, to see that no other handle has it |
| `HandleProtocol`, `OpenProtocol` | GUID: read. The place: write, but for a mere test. The handle, the agent and the controller: open, as each way to open asks |
| `CloseProtocol`, `OpenProtocolInformation`, `ProtocolsPerHandle` | GUID: read. The handles: open. The places: write |
| `LocateHandle` | size: read and write. GUID: read. Key: known. Buffer: write, if it is large enough |
| `LocateHandleBuffer`, `LocateProtocol` | GUID: read. Key: known. The places: write |
| `RegisterProtocolNotify` | GUID: read. The event is known. The place: write |
| `LocateDevicePath` | GUID: read. The path's place: read and write. The path: each node read, within 4,096 bytes. The handle's place: write. Paths that are installed are read in the same way, and a bad one is passed over |
| `ConnectController` | the list of drivers: read, at most 32. The path: as above. The controller: open. `EFI_DRIVER_BINDING_PROTOCOL`: read each time, and its three functions are code, or the driver is passed over |
| `DisconnectController` | the three handles: open, if not 0, and the driver has a binding protocol. The binding protocol as above |
| `InstallConfigurationTable` | GUID: read. The table is passed on as it is |
| `LoadImage` | the image's place: write. The parent has `EFI_LOADED_IMAGE_PROTOCOL`. The file: read, all of it. The path: as above. A program's `LoadFile` is code, or it is not called. If it says that it wrote more than there was room for, nothing is loaded |
| `StartImage` | the image is loaded and not started. The place for the data: write, if not 0, and then the one for its size too |
| `Exit` | the image is the one that runs, or is not started. The data is handed to who started it, unread |
| `UnloadImage` | the image is loaded. If it is started, `Unload` in its `EFI_LOADED_IMAGE_PROTOCOL` is read and is code, or `EFI_UNSUPPORTED` |
| `ExitBootServices` | the image has `EFI_LOADED_IMAGE_PROTOCOL`. The key is the map's |
| `CalculateCrc32` | data: read. The place: write |
| `CopyMem`, `SetMem` | source: read. Destination: write. Otherwise nothing is done |
| `SetWatchdogTimer`, `ResetSystem` | the text is not read |
| `GetNextMonotonicCount` | the place: write |

The protocols of step 5. Each function first checks that its first argument is the protocol's own
address, or gives `EFI_INVALID_PARAMETER`.

| Call | Checked |
|---|---|
| `ReadBlocks`, `WriteBlocks` | nothing to do is no error. Then the medium, a disk that cannot be written, the size, the blocks, and last the buffer: write for a read, all of it, and read for a write |
| `FlushBlocks`, `Reset` of any protocol | no other pointers |
| `GetRNG` | algorithm: read, if not 0. Buffer: write, all of it |
| `GetInfo` of random numbers | size: read and write. List: write, if it is large enough |
| `OutputString`, `TestString` | the string: read, up to its zero, before anything is printed. One without an end within 2^20 characters is refused |
| `QueryMode` | columns and rows: write |
| `SetMode`, `SetAttribute`, `ClearScreen`, `SetCursorPosition`, `EnableCursor` | no other pointers |
| `ReadKeyStroke`, `ReadKeyStrokeEx` | the place: write, before a key is taken |
| `SetState` | the state: read |
| `RegisterKeyNotify`, `UnregisterKeyNotify` | the key: read. The function: code. The place: write. A registration is one that was given out |
| Device path utilities, and paths to text | these have no such first argument and no status, so they answer 0. Each path and node: read, within 4,096 bytes, and copied before the answer is written |

The protocols of step 6. The first argument of a file system or a file is checked in the same way: it
is one that the firmware made and that is not closed. The one of the name comparison is not used.

| Call | Checked |
|---|---|
| `OpenVolume` | the place: write |
| `Open` | the place: write. The name: read, up to its zero, and at most 255 characters |
| `Close`, `Delete`, `Flush`, `SetPosition` | no other pointers |
| `Read` | size: read and write. The buffer: write, all that will be filled, before the disk is asked. If the disk fails on the way, the buffer may be filled in part, and the position stays |
| `Write` | nothing, since it is refused |
| `GetPosition` | the place: write |
| `GetInfo` | the GUID: read. Size: read and write. Buffer: write, if it is large enough |
| `SetInfo` | the GUID: read |
| `StriColl`, `MetaiMatch`, `StrLwr`, `StrUpr`, `FatToStr`, `StrToFat` | these have no status, so with a bad pointer they change nothing or answer 0. Strings: read, up to the zero, within 1,024 characters, and write for those that are changed |

The runtime services, until boot services end. After that the addresses are the operating system's,
and nothing can check them.

| Call | Checked |
|---|---|
| `GetVariable` | name: read, up to its zero, and at most 32 KiB. Vendor: read. Size: read and write. Attributes: write, if not 0. Data: write, if it is large enough |
| `GetNextVariableName` | size: read and write. Name and vendor: read, and write for the answer. The name has its zero within the size |
| `SetVariable` | name, vendor and data: read |
| `QueryVariableInfo` | the three places: write |
| `GetTime`, `SetTime` | time: write, or read. Capabilities: write, if not 0 |

The HII protocols of step 7. Their first argument is not used.

| Call | Checked |
|---|---|
| `NewPackageList`, `UpdatePackageList` | the list: read, all of the length it states. Its packages have to fill it, and each package of strings or of keyboard layouts has to make sense from its first byte to its last, or `EFI_INVALID_PARAMETER`. It is copied. The place: write |
| `RemovePackageList`, `UnregisterPackageNotify` | the handle is one that was given out and is still there |
| `ListPackageLists`, `ExportPackageLists` | size: read and write. GUID: read, for the kind that has one. Buffer: write, if it is large enough |
| `RegisterPackageNotify` | GUID as above. The function: code. The place: write |
| `FindKeyboardLayouts`, `GetKeyboardLayout`, `SetKeyboardLayout` | size: read and write. GUID: read. Buffer: write, if it is large enough |
| `GetPackageListHandle` | the place: write |
| `NewString`, `SetString` | strings: read, up to the zero. Languages: read, at most 127 characters. A font: read, and one that the database has. The number's place: write |
| `GetString`, `GetLanguages`, `GetSecondaryLanguages` | size: read and write. Buffer: write, if it is large enough. The font's place: write, if not 0 |

A function that hears of changes learns where the package is in the database, so a program can write
there. Each use reads the package with the proved core again.

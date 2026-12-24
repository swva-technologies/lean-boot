<!-- SPDX-License-Identifier: MIT -->
# Services and protocols

Every UEFI service, and every protocol EBBR names or a boot loader is likely to ask for.
The first release follows UEFI 2.11, reduced to EBBR 2.4.0 (11 March 2026, the latest
release when this was written on 24 December 2026).

- **Yes**: implemented. The number is the plan's step. The memory services
  of step 3 are built, but no program can call them before step 4 starts one.
- **Unsupported**: the function exists and returns `EFI_UNSUPPORTED`, or the other error
  named.
- **Absent**: the protocol is not installed, so a search for it finds nothing.

## Boot services

UEFI requires every function pointer to be valid, so none is absent.

| Service | State | Notes |
|---|---|---|
| `RaiseTPL`, `RestoreTPL` | Yes, 4 | |
| `AllocatePages`, `FreePages` | Yes, 3 | runtime, reserved and NVS types are rounded to 64 KiB and freed only as a whole; page 0 is never given out. Types 7, 8 and 11 to `0x6fffffff` are refused |
| `GetMemoryMap` | Yes, 3 | descriptors of 40 bytes, version 1. A buffer that is too small is left alone |
| `AllocatePool`, `FreePool` | Yes, 3 | each block has pages of its own (D19) |
| `CreateEvent`, `CreateEventEx`, `CloseEvent` | Yes, 4 | a fixed number of events |
| `SetTimer`, `SignalEvent`, `CheckEvent` | Yes, 4 | |
| `WaitForEvent` | Yes, 4 | sleeps with `WFI` |
| `InstallProtocolInterface`, `ReinstallProtocolInterface`, `UninstallProtocolInterface` | Yes, 4 | |
| `InstallMultipleProtocolInterfaces`, `UninstallMultipleProtocolInterfaces` | Yes, 4 | variadic in C, so entered through a few lines of assembly |
| `HandleProtocol`, `OpenProtocol`, `CloseProtocol`, `OpenProtocolInformation` | Yes, 4 | |
| `ProtocolsPerHandle`, `LocateHandle`, `LocateHandleBuffer`, `LocateProtocol`, `LocateDevicePath`, `RegisterProtocolNotify` | Yes, 4 | |
| `ConnectController`, `DisconnectController` | Yes, 4 | works for drivers a program installed; EBBR drops the override protocols |
| `InstallConfigurationTable` | Yes, 4 | |
| `LoadImage`, `StartImage`, `Exit`, `UnloadImage` | Yes, 4 | from memory; from a device path in 6, through the file system or `EFI_LOAD_FILE_PROTOCOL` |
| `ExitBootServices` | Yes, 3 | see below |
| `Stall`, `SetWatchdogTimer` | Yes, 4 | the watchdog resets the guest; the boot manager sets it to 5 minutes |
| `CalculateCrc32`, `CopyMem`, `SetMem` | Yes, 4 | |
| `GetNextMonotonicCount` | Returns `EFI_DEVICE_ERROR` | it needs storage that survives a restart; EBBR names this error and forbids `EFI_UNSUPPORTED` |

**`ExitBootServices`.** The map key is checked first. A stale key returns
`EFI_INVALID_PARAMETER`, runs no notification function and changes nothing. With the
current key, the `BEFORE_EXIT_BOOT_SERVICES` group is notified, and the key is checked again,
because those functions may still allocate. If it went stale, the call fails there; what
the notification functions did stays done. Then the timer stops, `EXIT_BOOT_SERVICES` is
notified, the devices are reset and boot services end.

**When memory runs out.** The map has room for 1,024 entries. A call that would need one more
returns `EFI_OUT_OF_RESOURCES` and changes nothing. That can be `FreePages`. Pages of one type
that touch are one entry, even if several calls gave them out, so freeing what one of those calls
gave out can split the entry. `FreePool` never needs room.

## Runtime services

| Service | Before `ExitBootServices` | After | Notes |
|---|---|---|---|
| `GetTime`, `SetTime` | Yes, 7, if there is a clock; else unsupported | Unsupported | afterwards the clock is the operating system's, by EBBR |
| `GetWakeupTime`, `SetWakeupTime` | Unsupported | Unsupported | no wake-up device |
| `SetVirtualAddressMap`, `ConvertPointer` | Unsupported | Yes, 7 | defined only for run time |
| `GetVariable`, `GetNextVariableName`, `QueryVariableInfo` | Yes, 7 | Yes, 7 | afterwards only variables marked for run time |
| `SetVariable` | Yes, 7 | Unsupported | lost at power-off and at restart; see gap G9 of the [contract](PLATFORM_CONTRACT.md) |
| `ResetSystem` | Yes, 7 | Yes, 7 | PSCI; every reset is a cold one |
| `GetNextHighMonotonicCount` | Unsupported | Unsupported | goes with the counter above |
| `UpdateCapsule`, `QueryCapsuleCapabilities` | Unsupported | Unsupported | Odo replaces the firmware's image file, which EBBR calls an out-of-band update |

`EFI_RT_PROPERTIES_TABLE` states `RuntimeServicesSupported = 0x25b0`: reading variables,
their sizes, the two address services and reset.

**Variables with a special meaning.** `BootNext`, `BootOrder`, `Boot####` and `BootCurrent`
work as UEFI says; `BootNext` is deleted before its option starts. `OsIndicationsSupported` is
0, so `OsIndications` is accepted and has no effect. Authenticated writes are unsupported.

## Protocols the firmware installs

| Protocol | State | Notes |
|---|---|---|
| `EFI_LOADED_IMAGE_PROTOCOL`, `EFI_LOADED_IMAGE_DEVICE_PATH_PROTOCOL` | Yes, 4 | on each image |
| `EFI_DEVICE_PATH_PROTOCOL` | Yes, 5 | on each device and partition |
| `EFI_DEVICE_PATH_UTILITIES_PROTOCOL` | Yes, 5 | |
| `EFI_DEVICE_PATH_TO_TEXT_PROTOCOL` | Yes, 5 | required by EBBR |
| `EFI_SIMPLE_TEXT_OUTPUT_PROTOCOL` | Yes, 5 | UTF-8 and terminal control sequences on the virtio console; the debug console before that |
| `EFI_SIMPLE_TEXT_INPUT_PROTOCOL`, `EFI_SIMPLE_TEXT_INPUT_EX_PROTOCOL` | Yes, 5 | both required by EBBR |
| `EFI_BLOCK_IO_PROTOCOL` | Yes, 5 | on disks, and in 6 on partitions. Writes are passed on, since a boot loader may update its own state; the firmware itself never writes |
| `EFI_RNG_PROTOCOL` | Yes, 5 | if there is an entropy device |
| `EFI_SIMPLE_FILE_SYSTEM_PROTOCOL`, `EFI_FILE_PROTOCOL` | Yes, 6 | FAT12, FAT16, FAT32; read-only, so a write returns `EFI_WRITE_PROTECTED` |
| `EFI_UNICODE_COLLATION_PROTOCOL` | Yes, 6 | required by EBBR. English, upper and lower case as FAT needs them |
| `EFI_HII_DATABASE_PROTOCOL`, `EFI_HII_STRING_PROTOCOL` | Yes, 7 | required by EBBR "by EFI shell and for compliance testing". No boot loader we know of needs them; see the open point in [`DECISIONS.md`](DECISIONS.md) |
| `EFI_MEMORY_ATTRIBUTE_PROTOCOL` | Absent | not in EBBR 2.4.0, though its next draft asks for it from firmware that enforces W^X. Some released arm64 shims crash when it is there ([Ubuntu bug 2037137](https://bugs.launchpad.net/bugs/2037137)). Decided with D8 |
| `EFI_SIMPLE_NETWORK_PROTOCOL`, HTTP and PXE boot | Absent | network boot is out of scope. **Known gap**: EBBR requires the first on a platform with a network device, which an Odo guest may have |
| `EFI_LOAD_FILE_PROTOCOL`, `EFI_LOAD_FILE2_PROTOCOL` | Absent | the firmware uses the first if a program installs it. GRUB and Linux use the second between themselves |
| `EFI_DISK_IO_PROTOCOL` | Absent | not required by EBBR |
| `EFI_DECOMPRESS_PROTOCOL` | Absent | not required by EBBR; compressed kernels unpack themselves |
| `EFI_GRAPHICS_OUTPUT_PROTOCOL` | Absent | no graphics |
| `EFI_TCG2_PROTOCOL` | Absent | no TPM. shim's fallback program restarts the machine after adding boot entries only when there is a TPM, and variables would be lost in that restart |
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
| GPT | Yes, 6: version 1 headers, at most 1,024 entries of 128 to 512 bytes |
| MBR | Yes, 6: the four primary partitions. Partitions inside an extended one are not found |
| El Torito (optical images) | **Known gap**: EBBR requires it, and it is out of scope for now |
| FAT names | Yes, 6: long names, and short ones |
| Programs | PE32+ for AArch64 with 4 KiB or larger section alignment. A file with code and writable data in one page is refused |

What real files look like, read on 24 December 2026: in Ubuntu 24.04's shim 15.8, its GRUB
2.12 and its 7.0.0-56 kernel for arm64, all sections are 4 KiB-aligned and none is both
writable and executable. Debian's and Fedora's have not been read yet.

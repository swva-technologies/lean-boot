// SPDX-License-Identifier: MIT
//! The tables that a program is given (chapter 4), and the functions in them.

use crate::{Address, Event, Guid, Handle, Status};

/// `EFI_TABLE_HEADER`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct Header {
    pub signature: u64,
    pub revision: u32,
    pub size: u32,
    pub crc32: u32,
    pub reserved: u32,
}

/// Version 2.11, the revision of each table. The minor version counts tenths.
pub const REVISION: u32 = 2 << 16 | 110;

/// `EFI_SYSTEM_TABLE`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct SystemTable {
    pub header: Header,
    pub firmware_vendor: Address,
    pub firmware_revision: u32,
    pub padding: u32,
    pub console_in_handle: Handle,
    pub console_in: Address,
    pub console_out_handle: Handle,
    pub console_out: Address,
    pub standard_error_handle: Handle,
    pub standard_error: Address,
    pub runtime_services: Address,
    pub boot_services: Address,
    pub configuration_count: u64,
    pub configuration_tables: Address,
}

impl SystemTable {
    /// `EFI_SYSTEM_TABLE_SIGNATURE`.
    pub const SIGNATURE: u64 = 0x5453_5953_2049_4249;
}

/// `EFI_CONFIGURATION_TABLE`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(missing_docs)]
pub struct ConfigurationTable {
    pub name: Guid,
    pub table: Address,
}

/// `EFI_MEMORY_ATTRIBUTES_TABLE`, up to its entries, which are memory descriptors.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(missing_docs)]
pub struct MemoryAttributes {
    pub version: u32,
    pub count: u32,
    pub each: u32,
    pub flags: u32,
}

/// `EFI_OPEN_PROTOCOL_INFORMATION_ENTRY`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(missing_docs)]
pub struct OpenProtocolInformation {
    pub agent: Handle,
    pub controller: Handle,
    pub attributes: u32,
    pub count: u32,
}

/// Declares a table of functions, and checks that it has the size the specification gives.
macro_rules! services {
    (
        $(#[$about:meta])* $table:ident, $size:literal;
        $($(#[$doc:meta])* $name:ident: ($($argument:ident: $type:ty),*) $(-> $answer:ty)?,)*
    ) => {
        $(#[$about])*
        #[repr(C)]
        #[derive(Clone, Copy, Debug)]
        pub struct $table {
            /// The header.
            pub header: Header,
            $($(#[$doc])* pub $name: unsafe extern "efiapi" fn($($argument: $type),*) $(-> $answer)?,)*
        }
        const _: () = assert!(size_of::<$table>() == $size);
    };
}

services! {
    /// `EFI_BOOT_SERVICES`.
    BootServices, 376;
    /// `RaiseTPL`.
    raise_tpl: (new: u64) -> u64,
    /// `RestoreTPL`.
    restore_tpl: (old: u64),
    /// `AllocatePages`.
    allocate_pages: (mode: u32, kind: u32, count: u64, memory: Address) -> Status,
    /// `FreePages`.
    free_pages: (memory: Address, count: u64) -> Status,
    /// `GetMemoryMap`.
    get_memory_map: (size: Address, map: Address, key: Address, descriptor_size: Address,
        version: Address) -> Status,
    /// `AllocatePool`.
    allocate_pool: (kind: u32, size: u64, buffer: Address) -> Status,
    /// `FreePool`.
    free_pool: (buffer: Address) -> Status,
    /// `CreateEvent`.
    create_event: (kind: u32, tpl: u64, function: Address, context: Address, event: Address)
        -> Status,
    /// `SetTimer`.
    set_timer: (event: Event, kind: u32, time: u64) -> Status,
    /// `WaitForEvent`.
    wait_for_event: (count: u64, events: Address, index: Address) -> Status,
    /// `SignalEvent`.
    signal_event: (event: Event) -> Status,
    /// `CloseEvent`.
    close_event: (event: Event) -> Status,
    /// `CheckEvent`.
    check_event: (event: Event) -> Status,
    /// `InstallProtocolInterface`.
    install_protocol_interface: (handle: Address, protocol: Address, kind: u32,
        interface: Address) -> Status,
    /// `ReinstallProtocolInterface`.
    reinstall_protocol_interface: (handle: Handle, protocol: Address, old: Address, new: Address)
        -> Status,
    /// `UninstallProtocolInterface`.
    uninstall_protocol_interface: (handle: Handle, protocol: Address, interface: Address)
        -> Status,
    /// `HandleProtocol`.
    handle_protocol: (handle: Handle, protocol: Address, interface: Address) -> Status,
    /// Reserved. The firmware puts a function here that only refuses.
    reserved: () -> Status,
    /// `RegisterProtocolNotify`.
    register_protocol_notify: (protocol: Address, event: Event, registration: Address) -> Status,
    /// `LocateHandle`.
    locate_handle: (search: u32, protocol: Address, key: Address, size: Address, buffer: Address)
        -> Status,
    /// `LocateDevicePath`.
    locate_device_path: (protocol: Address, path: Address, device: Address) -> Status,
    /// `InstallConfigurationTable`.
    install_configuration_table: (name: Address, table: Address) -> Status,
    /// `LoadImage`.
    load_image: (boot_policy: u8, parent: Handle, path: Address, source: Address, size: u64,
        image: Address) -> Status,
    /// `StartImage`.
    start_image: (image: Handle, exit_size: Address, exit_data: Address) -> Status,
    /// `Exit`.
    exit: (image: Handle, status: Status, exit_size: u64, exit_data: Address) -> Status,
    /// `UnloadImage`.
    unload_image: (image: Handle) -> Status,
    /// `ExitBootServices`.
    exit_boot_services: (image: Handle, key: u64) -> Status,
    /// `GetNextMonotonicCount`.
    get_next_monotonic_count: (count: Address) -> Status,
    /// `Stall`.
    stall: (microseconds: u64) -> Status,
    /// `SetWatchdogTimer`.
    set_watchdog_timer: (seconds: u64, code: u64, size: u64, data: Address) -> Status,
    /// `ConnectController`.
    connect_controller: (controller: Handle, drivers: Address, path: Address, recursive: u8)
        -> Status,
    /// `DisconnectController`.
    disconnect_controller: (controller: Handle, driver: Handle, child: Handle) -> Status,
    /// `OpenProtocol`.
    open_protocol: (handle: Handle, protocol: Address, interface: Address, agent: Handle,
        controller: Handle, attributes: u32) -> Status,
    /// `CloseProtocol`.
    close_protocol: (handle: Handle, protocol: Address, agent: Handle, controller: Handle)
        -> Status,
    /// `OpenProtocolInformation`.
    open_protocol_information: (handle: Handle, protocol: Address, entries: Address,
        count: Address) -> Status,
    /// `ProtocolsPerHandle`.
    protocols_per_handle: (handle: Handle, protocols: Address, count: Address) -> Status,
    /// `LocateHandleBuffer`.
    locate_handle_buffer: (search: u32, protocol: Address, key: Address, count: Address,
        buffer: Address) -> Status,
    /// `LocateProtocol`.
    locate_protocol: (protocol: Address, registration: Address, interface: Address) -> Status,
    /// `InstallMultipleProtocolInterfaces`, which takes any number of arguments. Those after
    /// the first are pairs of a protocol and an interface, and then a 0. Arguments of 64 bits
    /// are passed the same way whether or not their number is fixed.
    install_multiple: (handle: Address, a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64,
        h: u64, i: u64, j: u64) -> Status,
    /// `UninstallMultipleProtocolInterfaces`, like the one above.
    uninstall_multiple: (handle: Handle, a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64,
        h: u64, i: u64, j: u64) -> Status,
    /// `CalculateCrc32`.
    calculate_crc32: (data: Address, size: u64, crc32: Address) -> Status,
    /// `CopyMem`.
    copy_mem: (to: Address, from_: Address, length: u64),
    /// `SetMem`.
    set_mem: (buffer: Address, size: u64, value: u8),
    /// `CreateEventEx`.
    create_event_ex: (kind: u32, tpl: u64, function: Address, context: Address, group: Address,
        event: Address) -> Status,
}

impl BootServices {
    /// `EFI_BOOT_SERVICES_SIGNATURE`.
    pub const SIGNATURE: u64 = 0x5652_4553_544f_4f42;
}

services! {
    /// `EFI_RUNTIME_SERVICES`.
    RuntimeServices, 136;
    /// `GetTime`.
    get_time: (time: Address, capabilities: Address) -> Status,
    /// `SetTime`.
    set_time: (time: Address) -> Status,
    /// `GetWakeupTime`.
    get_wakeup_time: (enabled: Address, pending: Address, time: Address) -> Status,
    /// `SetWakeupTime`.
    set_wakeup_time: (enable: u8, time: Address) -> Status,
    /// `SetVirtualAddressMap`.
    set_virtual_address_map: (size: u64, descriptor_size: u64, version: u32, map: Address)
        -> Status,
    /// `ConvertPointer`.
    convert_pointer: (disposition: u64, address: Address) -> Status,
    /// `GetVariable`.
    get_variable: (name: Address, vendor: Address, attributes: Address, size: Address,
        data: Address) -> Status,
    /// `GetNextVariableName`.
    get_next_variable_name: (size: Address, name: Address, vendor: Address) -> Status,
    /// `SetVariable`.
    set_variable: (name: Address, vendor: Address, attributes: u32, size: u64, data: Address)
        -> Status,
    /// `GetNextHighMonotonicCount`.
    get_next_high_monotonic_count: (count: Address) -> Status,
    /// `ResetSystem`.
    reset_system: (kind: u32, status: Status, size: u64, data: Address),
    /// `UpdateCapsule`.
    update_capsule: (headers: Address, count: u64, list: Address) -> Status,
    /// `QueryCapsuleCapabilities`.
    query_capsule_capabilities: (headers: Address, count: u64, most: Address, reset: Address)
        -> Status,
    /// `QueryVariableInfo`.
    query_variable_info: (attributes: u32, most: Address, left: Address, largest: Address)
        -> Status,
}

impl RuntimeServices {
    /// `EFI_RUNTIME_SERVICES_SIGNATURE`.
    pub const SIGNATURE: u64 = 0x5652_4553_544e_5552;
}

/// The entry point of a program.
pub type Entry = unsafe extern "efiapi" fn(Handle, Address) -> Status;
/// The function of an event.
pub type Notify = unsafe extern "efiapi" fn(Event, Address);

const _: () = assert!(size_of::<SystemTable>() == 120);
const _: () = assert!(core::mem::offset_of!(SystemTable, boot_services) == 96);
const _: () = assert!(size_of::<ConfigurationTable>() == 24);
const _: () = assert!(size_of::<OpenProtocolInformation>() == 24);
// Fields far apart are where the specification has them, so none between them is missing.
const _: () = assert!(core::mem::offset_of!(BootServices, install_protocol_interface) == 128);
const _: () = assert!(core::mem::offset_of!(BootServices, load_image) == 200);
const _: () = assert!(core::mem::offset_of!(BootServices, stall) == 248);
const _: () = assert!(core::mem::offset_of!(BootServices, open_protocol) == 280);
const _: () = assert!(core::mem::offset_of!(BootServices, create_event_ex) == 368);
const _: () = assert!(core::mem::offset_of!(RuntimeServices, get_variable) == 72);
const _: () = assert!(core::mem::offset_of!(RuntimeServices, reset_system) == 104);

// SPDX-License-Identifier: MIT
//! The tables, and the services that are about neither memory, events nor handles.

use lean_boot_uefi::protocols::{DEVICE_TREE_TABLE, RUNTIME_PROPERTIES_TABLE};
use lean_boot_uefi::tables::{
    BootServices, ConfigurationTable, Header, REVISION, RuntimeServices, SystemTable,
};
use lean_boot_uefi::{Address, Guid, Status};

use crate::guest::{NOWHERE, at, call, conclude, read, runtime, same, system, system_at, write};

/// Checks the header of a table, whose checksum is that of the table with 0 in its place.
fn header(table: Address, signature: u64, size: usize) {
    let header: Header = read(table);
    same!(header.signature, signature);
    same!((header.revision, header.reserved), (REVISION, 0));
    same!(header.size as usize, size);
    let mut copy = [0_u8; 512];
    call!(copy_mem(at(copy.as_mut_ptr()), table, size as u64));
    write::<u32>(at(copy.as_ptr()).saturating_add(16), 0);
    let mut sum = 0_u32;
    let done = call!(calculate_crc32(
        at(copy.as_ptr()),
        size as u64,
        at(&raw mut sum)
    ));
    same!(done, Status::SUCCESS);
    same!(sum, header.crc32);
}

fn system_header() {
    header(
        system_at(),
        SystemTable::SIGNATURE,
        size_of::<SystemTable>(),
    );
}

pub(crate) fn test() -> Status {
    let table = system();
    system_header();
    header(
        table.boot_services,
        BootServices::SIGNATURE,
        size_of::<BootServices>(),
    );
    header(
        table.runtime_services,
        RuntimeServices::SIGNATURE,
        size_of::<RuntimeServices>(),
    );
    same!(read::<u16>(table.firmware_vendor), u16::from(b'l'));
    configuration();
    bytes();
    // SAFETY: these are UEFI's own arguments, or wrong ones, and all that is asked is refused.
    unsafe {
        let r = runtime();
        same!((r.get_wakeup_time)(0, 0, 0), Status::UNSUPPORTED);
        same!((r.set_wakeup_time)(0, 0), Status::UNSUPPORTED);
        same!((r.get_next_high_monotonic_count)(0), Status::UNSUPPORTED);
        same!((r.convert_pointer)(0, 0), Status::UNSUPPORTED);
        same!(
            (r.set_virtual_address_map)(0, 40, 1, 0),
            Status::UNSUPPORTED
        );
        same!((r.update_capsule)(0, 0, 0), Status::UNSUPPORTED);
        same!(
            (r.query_capsule_capabilities)(0, 0, 0, 0),
            Status::UNSUPPORTED
        );
    }
    let mut count = 0_u64;
    same!(
        call!(get_next_monotonic_count(at(&raw mut count))),
        Status::DEVICE_ERROR
    );
    same!(
        call!(get_next_monotonic_count(0)),
        Status::INVALID_PARAMETER
    );
    same!(call!(reserved()), Status::UNSUPPORTED);
    same!(call!(set_watchdog_timer(0, 0, 0, 0)), Status::SUCCESS);
    conclude("tables")
}

/// The configuration table of this name.
pub(crate) fn find(name: Guid) -> Option<Address> {
    let table = system();
    (0..table.configuration_count).find_map(|i| {
        let place = table
            .configuration_tables
            .saturating_add(i.saturating_mul(24));
        let entry: ConfigurationTable = read(place);
        (entry.name == name).then_some(entry.table)
    })
}

/// The configuration tables.
fn configuration() {
    let tree = find(DEVICE_TREE_TABLE).unwrap_or(0);
    same!(tree % 8, 0);
    same!(read::<u32>(tree), 0xd00d_feed_u32.to_be());
    let properties: [u16; 4] = read(find(RUNTIME_PROPERTIES_TABLE).unwrap_or(0));
    same!(properties, [1, 8, 0x24b0, 0]);
    let before = system().configuration_count;
    same!(before, 3);
    let name = Guid::new(1, 2, 3, [4; 8]);
    let install = |name, table| call!(install_configuration_table(name, table));
    same!(install(at(&name), 0), Status::NOT_FOUND);
    for table in [0x1000, 0x2000] {
        same!(install(at(&name), table), Status::SUCCESS);
        same!(find(name), Some(table));
        same!(system().configuration_count, before + 1);
        system_header();
    }
    same!(install(at(&name), 0), Status::SUCCESS);
    same!((find(name), system().configuration_count), (None, before));
    for bad in [0, NOWHERE] {
        same!(install(bad, 1), Status::INVALID_PARAMETER);
    }
    // Three places are taken, so 29 more fit.
    let names: [Guid; 32] = core::array::from_fn(|i| Guid::new(9, i as u16, 9, [9; 8]));
    for (i, name) in names.iter().enumerate() {
        let full = if i < 29 {
            Status::SUCCESS
        } else {
            Status::OUT_OF_RESOURCES
        };
        same!(install(at(name), 1), full);
    }
    for name in names.iter().take(29) {
        same!(install(at(name), 0), Status::SUCCESS);
    }
    system_header();
}

/// `CalculateCrc32`, `CopyMem` and `SetMem`.
fn bytes() {
    let mut sum = 0_u32;
    let digits = b"123456789";
    let place = at(&raw mut sum);
    same!(
        call!(calculate_crc32(at(digits), 9, place)),
        Status::SUCCESS
    );
    same!(sum, 0xcbf4_3926);
    for (data, size, place) in [
        (0, 9, place),
        (at(digits), 0, place),
        (at(digits), 9, 0),
        (NOWHERE, 9, place),
        (at(digits), u64::MAX, place),
        (at(digits), 9, NOWHERE),
        // The program's own constants cannot be written.
        (at(digits), 9, at(digits)),
    ] {
        same!(
            call!(calculate_crc32(data, size, place)),
            Status::INVALID_PARAMETER
        );
    }
    let mut some: [u8; 16] = core::array::from_fn(|i| i as u8);
    let start = at(some.as_mut_ptr());
    // Ranges that overlap are copied as if they did not.
    call!(copy_mem(start.saturating_add(2), start, 14));
    same!(some, [0, 1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]);
    call!(set_mem(start.saturating_add(1), 14, 0xaa));
    let mut wanted = [0xaa; 16];
    (wanted[0], wanted[15]) = (0, 13);
    same!(some, wanted);
    // These do nothing.
    call!(copy_mem(NOWHERE, start, 16));
    call!(copy_mem(start, NOWHERE, 16));
    call!(copy_mem(start, u64::MAX, 16));
    call!(set_mem(NOWHERE, 16, 0));
    call!(set_mem(0, 0, 0));
    same!(some, wanted);
}

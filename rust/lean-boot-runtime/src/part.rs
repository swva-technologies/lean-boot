// SPDX-License-Identifier: MIT
//! The runtime services as programs and the operating system call them.
//!
//! This code holds no address, and reaches its data by where the data is from here. So it goes
//! on working when the operating system moves both. It allocates nothing and cannot panic.
//!
//! After boot services have ended, the addresses that a caller gives are the operating system's,
//! which nothing here can check. The caller is trusted with them, as with any runtime service.

#![allow(unsafe_code)]
// The part runs on AArch64 alone, where an address has 64 bits.
#![allow(clippy::cast_possible_truncation)]

mod device;

use core::arch::{asm, global_asm};
use core::panic::PanicInfo;

use lean_boot_runtime::addresses::{self, DESCRIPTOR};
use lean_boot_runtime::lasting;
use lean_boot_runtime::services::{self, Get, Set};
use lean_boot_runtime::{DATA, Memory, OWN, Own, SIZE, Tables, psci};
use lean_boot_uefi::tables::{Header, SystemTable};
use lean_boot_uefi::{Address, Status};
use lean_boot_virtio::EXTENT;
use lean_boot_virtio::disk::SMALL;

// Where the services are, in the order of their table.
global_asm!(
    ".section .text.head, \"a\"",
    ".global part_start",
    "part_start:",
    ".word {} - part_start",
    ".word {} - part_start",
    ".word {} - part_start",
    ".word {} - part_start",
    ".word {} - part_start",
    ".word {} - part_start",
    ".word {} - part_start",
    ".word {} - part_start",
    ".word {} - part_start",
    ".word {} - part_start",
    ".word {} - part_start",
    ".word {} - part_start",
    ".word {} - part_start",
    ".word {} - part_start",
    sym get_time,
    sym set_time,
    sym get_wakeup_time,
    sym set_wakeup_time,
    sym set_virtual_address_map,
    sym convert_pointer,
    sym get_variable,
    sym get_next_variable_name,
    sym set_variable,
    sym get_next_high_monotonic_count,
    sym reset_system,
    sym update_capsule,
    sym query_capsule_capabilities,
    sym query_variable_info,
);

// The compiler calls these to copy, to fill and to compare. Those that come with Rust use the register
// x18, which an operating system may need for its interrupts while a service runs.
global_asm!(
    ".section .text.memcpy, \"ax\"",
    ".global memcpy",
    "memcpy:",
    "mov x3, x0",
    // Words as long as there are any, if both sides are aligned.
    "orr x4, x0, x1",
    "tst x4, #7",
    "b.ne 2f",
    "1:",
    "subs x5, x2, #8",
    "b.lo 2f",
    "ldr x4, [x1], #8",
    "str x4, [x3], #8",
    "mov x2, x5",
    "b 1b",
    "2:",
    "cbz x2, 3f",
    "ldrb w4, [x1], #1",
    "strb w4, [x3], #1",
    "sub x2, x2, #1",
    "b 2b",
    "3:",
    "ret",
    ".global memset",
    "memset:",
    "mov x3, x0",
    "1:",
    "cbz x2, 2f",
    "strb w1, [x3], #1",
    "sub x2, x2, #1",
    "b 1b",
    "2:",
    "ret",
    ".global memcmp",
    "memcmp:",
    "mov x3, x0",
    "mov w0, wzr",
    "1:",
    "cbz x2, 2f",
    "ldrb w4, [x3], #1",
    "ldrb w5, [x1], #1",
    "sub x2, x2, #1",
    "subs w0, w4, w5",
    "b.eq 1b",
    "2:",
    "ret",
);

// SAFETY: the linker script puts this at the start of the part's data.
unsafe extern "C" {
    static mut kept: Tables;
}

/// The address of the part's data.
fn data() -> *mut Tables {
    &raw mut kept
}

/// What the part remembers.
fn own() -> *mut Own {
    let offset = usize::try_from(OWN).unwrap_or(0);
    data().wrapping_byte_add(offset).cast()
}

/// Declares a service. While boot services run it is the firmware's function.
macro_rules! service {
    ($i:literal, $name:ident($($argument:ident: $type:ty),*) $work:expr) => {
        extern "efiapi" fn $name($($argument: $type),*) -> Status {
            // SAFETY: the firmware has set this up, and changes it only between services.
            let hook = unsafe { (&raw const (*own()).hooks[$i]).read_volatile() };
            if hook != 0 {
                let hook = core::ptr::with_exposed_provenance::<()>(hook as usize);
                let hook: extern "efiapi" fn($($type),*) -> Status =
                    // SAFETY: the firmware has put its own function for this service there.
                    unsafe { core::mem::transmute(hook) };
                return hook($($argument),*);
            }
            // SAFETY: boot services have ended. By UEFI's rules no service is called while
            // another one runs, but for those that only refuse, so nothing else refers to this.
            let (own, tables) = unsafe { (&mut *own(), &mut *data()) };
            let work: fn(&mut Own, &mut Tables, $($type),*) -> Result<(), Status> = $work;
            work(own, tables, $($argument),*).into()
        }
    };
}

service!(0, get_time(time: Address, capabilities: Address) |_, _, _, _| Err(Status::UNSUPPORTED));
service!(1, set_time(time: Address) |_, _, _| Err(Status::UNSUPPORTED));
service!(2, get_wakeup_time(enabled: Address, pending: Address, time: Address)
    |_, _, _, _, _| Err(Status::UNSUPPORTED));
service!(3, set_wakeup_time(enable: u8, time: Address) |_, _, _, _| Err(Status::UNSUPPORTED));
service!(4, set_virtual_address_map(size: u64, each: u64, version: u32, map: Address)
    move_all);
service!(5, convert_pointer(disposition: u64, address: Address)
    |_, _, _, _| Err(Status::UNSUPPORTED));
service!(6, get_variable(name: Address, vendor: Address, attributes: Address, size: Address,
data: Address) |own, _, name, vendor, attributes, size, data| {
    let ask = Get { name, vendor, attributes, size, data };
    services::get(&mut own.variables, &mut Caller, ask)
});
service!(7, get_next_variable_name(size: Address, name: Address, vendor: Address)
|own, _, size, name, vendor| {
    services::next(&mut own.variables, &mut Caller, size, name, vendor)
});
service!(8, set_variable(name: Address, vendor: Address, attributes: u32, size: u64,
data: Address) |own, _, name, vendor, attributes, size, data| {
    let ask = Set { name, vendor, attributes, size, data };
    set(own, ask)
});
service!(9, get_next_high_monotonic_count(count: Address) |_, _, _| Err(Status::UNSUPPORTED));
service!(11, update_capsule(headers: Address, count: u64, list: Address)
    |_, _, _, _, _| Err(Status::UNSUPPORTED));
service!(12, query_capsule_capabilities(headers: Address, count: u64, most: Address,
    reset: Address) |_, _, _, _, _, _| Err(Status::UNSUPPORTED));
service!(13, query_variable_info(attributes: u32, most: Address, left: Address,
largest: Address) |own, _, attributes, most, left, largest| {
    services::query(&own.variables, &mut Caller, attributes, [most, left, largest], true)
});

/// `ResetSystem`. All but a shutdown restart the machine.
extern "efiapi" fn reset_system(kind: u32, status: Status, size: u64, reason: Address) {
    /// `EfiResetShutdown`.
    const SHUTDOWN: u32 = 2;
    // SAFETY: as in `service`.
    let (hook, method) = unsafe {
        let hook = (&raw const (*own()).hooks[10]).read_volatile();
        (hook, (&raw const (*own()).psci).read_volatile())
    };
    if hook != 0 {
        let hook = core::ptr::with_exposed_provenance::<()>(hook as usize);
        // SAFETY: as in `service`.
        let hook: extern "efiapi" fn(u32, Status, u64, Address) =
            unsafe { core::mem::transmute(hook) };
        return hook(kind, status, size, reason);
    }
    // `SYSTEM_OFF` and `SYSTEM_RESET`.
    let call: u64 = if kind == SHUTDOWN {
        0x8400_0008
    } else {
        0x8400_0009
    };
    // SAFETY: the call ends the machine and touches none of its memory. The device tree has said
    // how it is made.
    unsafe {
        match method {
            psci::HVC => asm!("hvc #0", inout("x0") call => _, clobber_abi("C")),
            psci::SMC => asm!("smc #0", inout("x0") call => _, clobber_abi("C")),
            _ => {}
        }
    }
    loop {
        // SAFETY: only waits.
        unsafe { asm!("wfi", options(nomem, nostack, preserves_flags)) };
    }
}

/// The memory of the operating system.
struct Caller;

impl Memory for Caller {
    fn bytes(&self, at: Address, length: u64) -> Result<&[u8], Status> {
        if at == 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        let from = core::ptr::with_exposed_provenance(at as usize);
        // SAFETY: UEFI has the caller name memory that can be read, and nothing changes it while
        // the service runs.
        Ok(unsafe { core::slice::from_raw_parts(from, length as usize) })
    }

    fn bytes_mut(&mut self, at: Address, length: u64) -> Result<&mut [u8], Status> {
        if at == 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        let to = core::ptr::with_exposed_provenance_mut(at as usize);
        // SAFETY: as above, and it can be written.
        Ok(unsafe { core::slice::from_raw_parts_mut(to, length as usize) })
    }
}

/// `SetVariable`. It works if there is a disk to keep variables on. A disk that has failed once is not
/// asked again, so it costs a caller its time limit only once.
fn set(own: &mut Own, ask: Set) -> Result<(), Status> {
    let Own {
        kept: disk,
        variables,
        ..
    } = own;
    let room = device::room(disk).ok_or(Status::UNSUPPORTED)?;
    if disk.failed {
        return Err(Status::DEVICE_ERROR);
    }
    let work = |store: &mut _| services::set(store, &Caller, ask);
    lasting::change(variables, room, disk, work, |disk, store, copy| {
        let done = device::save(disk, store, copy);
        disk.failed = done.is_err();
        done
    })
}

/// `SetVirtualAddressMap`. It works once, after boot services have ended, and is called at the
/// old addresses.
fn move_all(
    own: &mut Own,
    tables: &mut Tables,
    size: u64,
    each: u64,
    version: u32,
    map: Address,
) -> Result<(), Status> {
    if own.ended == 0 || own.moved != 0 {
        return Err(Status::UNSUPPORTED);
    }
    if version != 1 || each < DESCRIPTOR || size < each {
        return Err(Status::INVALID_PARAMETER);
    }
    let map = Caller.bytes(map, size)?;
    let start = (data().addr() as u64).wrapping_sub(DATA);
    let new = addresses::convert(map, each as usize, start, SIZE).ok_or(Status::NO_MAPPING)?;
    let disk = &mut own.kept;
    if disk.room != 0 {
        let room = size_of::<lasting::Room>() as u64;
        let places = [
            (disk.registers, EXTENT),
            (disk.area, SMALL.into()),
            (disk.room, room),
        ];
        let [registers, area, room] =
            places.map(|(at, length)| addresses::convert(map, each as usize, at, length));
        let (Some(registers), Some(area), Some(room)) = (registers, area, room) else {
            return Err(Status::NO_MAPPING);
        };
        // The device still knows the area by its old address.
        (disk.registers, disk.area, disk.room) = (registers, area, room);
    }
    // From here on nothing can fail.
    let moved = |address: Address| address.wrapping_sub(start).wrapping_add(new);
    own.moved = 1;
    for function in &mut tables.runtime.functions {
        *function = moved(*function);
    }
    let system = &mut tables.system;
    for address in [
        &mut system.firmware_vendor,
        &mut system.runtime_services,
        &mut system.configuration_tables,
    ] {
        *address = moved(*address);
    }
    let runtime = &raw mut tables.runtime;
    seal(runtime.cast(), size_of_val(&tables.runtime));
    seal((&raw mut tables.system).cast(), size_of::<SystemTable>());
    Ok(())
}

/// Sets the checksum of a table of the part's.
fn seal(table: *mut Header, size: usize) {
    // SAFETY: the table is one of the part's own and begins with a header, and `move_all` has no
    // other reference to it now.
    unsafe {
        (*table).crc32 = 0;
        let sum = lean_boot_crc32::of(core::slice::from_raw_parts(table.cast(), size));
        (*table).crc32 = sum;
    }
}

/// Nothing here panics: this names a function that is nowhere, so a part that could would not
/// link.
#[panic_handler]
fn panic(_: &PanicInfo<'_>) -> ! {
    unsafe extern "C" {
        safe fn the_runtime_part_can_panic() -> !;
    }
    the_runtime_part_can_panic()
}

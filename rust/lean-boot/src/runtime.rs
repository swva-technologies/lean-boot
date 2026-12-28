// SPDX-License-Identifier: MIT
//! The runtime part: putting it into memory that stays, and the runtime services while boot
//! services run. The part itself is `lean-boot-runtime`, a program of its own.

use core::mem::offset_of;

use lean_boot::memory::{self, Services};
use lean_boot_mapping::{PAGE, Use};
use lean_boot_memory::{Kind, Place};
use lean_boot_runtime::services::{self as variables, Get, Set};
use lean_boot_runtime::{DATA, OWN, Own, Places, Runtime, SERVICES, SIZE, Tables};
use lean_boot_uefi::files::Time;
use lean_boot_uefi::tables::{MemoryAttributes, RuntimeServices};
use lean_boot_uefi::{Address, Status};

use crate::kept::{self, Kept};
use crate::pointers::Reach;
use crate::processor;
use crate::secure_boot;
use crate::services::{self, serve, unsupported};
use crate::start;
use crate::state::State;
use crate::system::header;

/// The part, as the build of this crate has linked it.
const PART: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/runtime.bin"));
const _: () = assert!(PART.len() as u64 <= DATA);

/// The variables that programs can set are gone at every start, so the one that says which bits
/// of `OsIndications` mean something says that none does.
const INDICATIONS: u64 = 0;
/// The attributes of the variables that the firmware sets.
const ATTRIBUTES: u32 = variables::BOOT | variables::RUNTIME;
/// The most entries of the table of attributes, which has one page.
const ENTRIES: u64 = (PAGE - 16) / 40;
/// `EFI_MEMORY_RUNTIME`.
const RUNTIME: u64 = 1 << 63;
/// `EFI_MEMORY_RO`.
const READ_ONLY: u64 = 0x2_0000;
/// `EFI_MEMORY_XP`.
const NO_CODE: u64 = 0x4000;

/// The firmware's functions for the runtime services, in the order of their table.
fn hooks() -> [Address; SERVICES] {
    let refuse = unsupported as extern "efiapi" fn() -> Status as *const ();
    let functions = [
        get_time as extern "efiapi" fn(Address, Address) -> Status as *const (),
        set_time as extern "efiapi" fn(Address) -> Status as *const (),
        refuse,
        refuse,
        refuse,
        refuse,
        get_variable as extern "efiapi" fn(Address, Address, Address, Address, Address) -> Status
            as *const (),
        get_next_variable_name as extern "efiapi" fn(Address, Address, Address) -> Status
            as *const (),
        set_variable as extern "efiapi" fn(Address, Address, u32, u64, Address) -> Status
            as *const (),
        refuse,
        services::reset_system as extern "efiapi" fn(u32, Status, u64, Address) as *const (),
        refuse,
        refuse,
        query_variable_info as extern "efiapi" fn(u32, Address, Address, Address) -> Status
            as *const (),
    ];
    functions.map(|function| function.expose_provenance() as Address)
}

/// Where each service is from the start of the part.
fn places() -> Places {
    let mut places = [0; SERVICES];
    let (words, _) = PART.as_chunks::<4>();
    for (place, word) in places.iter_mut().zip(words) {
        *place = u32::from_le_bytes(*word);
    }
    places
}

/// Puts the part into memory of its own. Gives the address of its tables, which nobody has
/// filled in, and what it keeps.
pub(crate) fn load(
    memory: &mut Services<'_, { memory::WORDS }>,
    reach: &mut Reach,
) -> Result<(Address, &'static mut Own), Status> {
    let pages = SIZE.div_ceil(PAGE);
    let start = memory.allocate_pages(Place::ANY, Kind::RUNTIME_CODE, pages)?;
    let all = reach.bytes_mut(start, SIZE)?;
    all.fill(0);
    for (to, from) in all.iter_mut().zip(PART) {
        *to = *from;
    }
    let data = start.saturating_add(DATA);
    processor::publish_code(start, data);
    let code = DATA.div_ceil(PAGE);
    let tables = reach.tables();
    let permitted = tables
        .divide(start, code)
        .and_then(|()| tables.permit(start, code, Use::Code));
    permitted.map_err(|_| Status::OUT_OF_RESOURCES)?;
    let own: &'static mut Own = reach.keep(data.saturating_add(OWN))?;
    own.hooks = hooks();
    own.psci = start::psci();
    own.variables.start();
    Ok((data, own))
}

/// Takes away the variables that only the firmware may write. A disk can have such, from somebody else.
pub(crate) fn forget_own(own: &mut Own) {
    variables::forget_own(&mut own.variables);
}

/// Sets the variables by which the firmware says what it is and does. None of them is there.
pub(crate) fn declare(s: &mut State) -> Result<(), Status> {
    let supported = INDICATIONS.to_le_bytes();
    write(s.own, variables::INDICATIONS_SUPPORTED, &supported)?;
    if secure_boot::list(&s.reach).is_some() {
        write(s.own, variables::SECURE_BOOT, &[1])?;
        write(s.own, variables::SETUP_MODE, &[0])?;
        secure_boot::show(s)?;
    }
    Ok(())
}

/// Sets a variable of UEFI's own that programs can only read. Without bytes it goes away.
pub(crate) fn write(own: &mut Own, name: &[u8], data: &[u8]) -> Result<(), Status> {
    let global = variables::vendor_of(variables::GLOBAL);
    variables::write(&mut own.variables, global, name, ATTRIBUTES, data, false)
}

/// Sets the variable `db`, which says to programs which ones may start.
pub(crate) fn allowed(own: &mut Own, lists: &[u8]) -> Result<(), Status> {
    let owner = variables::vendor_of(variables::SECURITY_DATABASE);
    let (name, store) = (variables::ALLOWED, &mut own.variables);
    variables::write(store, owner, name, ATTRIBUTES, lists, false)
}

/// The table of the runtime services, for tables at an address.
pub(crate) fn services(tables: Address) -> Runtime {
    let start = tables.saturating_sub(DATA);
    Runtime {
        header: header(RuntimeServices::SIGNATURE, size_of::<RuntimeServices>()),
        functions: places().map(|place| start.saturating_add(place.into())),
    }
}

/// The address of the table that says what works after boot services have ended.
pub(crate) const fn properties(tables: Address) -> Address {
    tables.saturating_add(offset_of!(Tables, properties) as u64)
}

/// Fills in the table of attributes, by which an operating system keeps runtime code and data
/// apart (UEFI 2.11, section 4.6.4). It describes every entry of the memory map that stays for
/// the runtime, and in the part's own what is code and what is data.
pub(crate) fn describe(s: &mut State, at: Address) -> Result<(), Status> {
    let data = s.system;
    let start = data.saturating_sub(DATA);
    let mut count = 0_u32;
    let mut add = |s: &mut State, kind: Kind, start: Address, pages: u64, attribute: u64| {
        if u64::from(count) < ENTRIES {
            let place = u64::from(count).saturating_mul(40).saturating_add(16);
            let words = [kind.0.into(), start, 0, pages, attribute | RUNTIME];
            s.reach.store::<[u64; 5]>(at.saturating_add(place), words)?;
            count = count.saturating_add(1);
        }
        Ok::<_, Status>(())
    };
    let entries = s.memory.count();
    for i in 0..entries {
        let Some(entry) = s.memory.entry(i) else {
            continue;
        };
        if !matches!(entry.kind, Kind::RUNTIME_CODE | Kind::RUNTIME_DATA) {
            continue;
        }
        let end = entry.start.saturating_add(entry.pages.saturating_mul(PAGE));
        // Entries of one kind that touch can have become one.
        let mut from = entry.start;
        if (from..end).contains(&start) {
            let before = start.saturating_sub(from).div_ceil(PAGE);
            if before != 0 {
                add(s, entry.kind, from, before, 0)?;
            }
            let (code, rest) = (DATA, SIZE.saturating_sub(DATA));
            add(s, entry.kind, start, code.div_ceil(PAGE), READ_ONLY)?;
            add(s, entry.kind, data, rest.div_ceil(PAGE), NO_CODE)?;
            from = start.saturating_add(SIZE);
        }
        let left = end.saturating_sub(from).div_ceil(PAGE);
        if left != 0 {
            let attribute = if entry.kind == Kind::RUNTIME_DATA {
                NO_CODE
            } else {
                0
            };
            add(s, entry.kind, from, left, attribute)?;
        }
    }
    let table = MemoryAttributes {
        version: 1,
        count,
        each: 40,
        flags: 0,
    };
    s.reach.store(at, table)
}

/// Boot services have ended: from now on the part answers by itself, and has the disk.
pub(crate) fn end(own: &mut Own, kept: Option<Kept>) {
    if let Some(kept) = kept {
        kept.hand_over(own);
    }
    own.variables.close();
    own.ended = 1;
    own.hooks = [0; SERVICES];
}

/// `GetVariable`.
extern "efiapi" fn get_variable(
    name: Address,
    vendor: Address,
    attributes: Address,
    size: Address,
    data: Address,
) -> Status {
    let ask = Get {
        name,
        vendor,
        attributes,
        size,
        data,
    };
    serve(|s| variables::get(&mut s.own.variables, &mut s.reach, ask))
}

/// `GetNextVariableName`.
extern "efiapi" fn get_next_variable_name(size: Address, name: Address, vendor: Address) -> Status {
    serve(|s| variables::next(&mut s.own.variables, &mut s.reach, size, name, vendor))
}

/// `SetVariable`.
extern "efiapi" fn set_variable(
    name: Address,
    vendor: Address,
    attributes: u32,
    size: u64,
    data: Address,
) -> Status {
    let ask = Set {
        name,
        vendor,
        attributes,
        size,
        data,
    };
    serve(|s| kept::change(s, |store, reach| variables::set(store, reach, ask)))
}

/// `QueryVariableInfo`.
extern "efiapi" fn query_variable_info(
    attributes: u32,
    most: Address,
    left: Address,
    largest: Address,
) -> Status {
    let places = [most, left, largest];
    serve(|s| variables::query(&s.own.variables, &mut s.reach, attributes, places, false))
}

/// `GetTime`.
extern "efiapi" fn get_time(place: Address, capabilities: Address) -> Status {
    /// The clock counts seconds, and nothing is known of how exact it is. It goes on in between.
    const SECONDS: [u32; 3] = [1, 0, 0];
    serve(|s| {
        s.reach.can_store::<Time>(place)?;
        if capabilities != 0 {
            s.reach.can_store::<[u32; 3]>(capabilities)?;
        }
        let time = s.dates.get().ok_or(Status::UNSUPPORTED)?;
        s.reach.store(place, time)?;
        if capabilities != 0 {
            s.reach.store(capabilities, SECONDS)?;
        }
        Ok(())
    })
}

/// `SetTime`.
extern "efiapi" fn set_time(place: Address) -> Status {
    serve(|s| {
        let time: Time = s.reach.load(place)?;
        s.dates.set(&time)
    })
}

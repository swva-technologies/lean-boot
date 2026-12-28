// SPDX-License-Identifier: MIT
//! The tables that programs are given: the system table, the services, and the configuration
//! tables (UEFI 2.11, chapter 4).

use core::fmt::Write;

use lean_boot_mapping::PAGE;
use lean_boot_memory::{Kind, Place};
use lean_boot_runtime::{Properties, TABLES, Tables, VENDOR};
use lean_boot_uefi::protocols::{
    DEVICE_TREE_TABLE, MEMORY_ATTRIBUTES_TABLE, RUNTIME_PROPERTIES_TABLE,
};
use lean_boot_uefi::tables::{
    BootServices, ConfigurationTable, Header, REVISION, RuntimeServices, SystemTable,
};
use lean_boot_uefi::{Address, Guid, Handle, Status, groups};

use crate::protocols as p;
use crate::registers::Console;
use crate::services::{self, serve};
use crate::state::{State, with};
use crate::{calls, controllers, images, runtime, terminal, time};

/// A header, whose checksum is set later.
pub(crate) fn header(signature: u64, size: usize) -> Header {
    Header {
        signature,
        revision: REVISION,
        size: u32::try_from(size).unwrap_or(0),
        crc32: 0,
        reserved: 0,
    }
}

/// The boot services.
fn boot_services() -> BootServices {
    let [install_multiple, uninstall_multiple] = calls::listed();
    BootServices {
        header: header(BootServices::SIGNATURE, size_of::<BootServices>()),
        raise_tpl: time::raise_tpl,
        restore_tpl: time::restore_tpl,
        allocate_pages: services::allocate_pages,
        free_pages: services::free_pages,
        get_memory_map: services::get_memory_map,
        allocate_pool: services::allocate_pool,
        free_pool: services::free_pool,
        create_event: services::create_event,
        set_timer: services::set_timer,
        wait_for_event: services::wait_for_event,
        signal_event: services::signal_event,
        close_event: services::close_event,
        check_event: services::check_event,
        install_protocol_interface: p::install_protocol,
        reinstall_protocol_interface: p::reinstall_protocol,
        uninstall_protocol_interface: p::uninstall_protocol,
        handle_protocol: p::handle_protocol,
        reserved: services::unsupported,
        register_protocol_notify: p::register_protocol_notify,
        locate_handle: p::locate_handle,
        locate_device_path: p::locate_device_path,
        install_configuration_table,
        load_image: images::load_image,
        start_image: images::start_image,
        exit: images::exit,
        unload_image: images::unload_image,
        exit_boot_services: services::exit_boot_services,
        get_next_monotonic_count: services::get_next_monotonic_count,
        stall: time::stall,
        set_watchdog_timer: services::set_watchdog_timer,
        connect_controller: controllers::connect_controller,
        disconnect_controller: controllers::disconnect_controller,
        open_protocol: p::open_protocol,
        close_protocol: p::close_protocol,
        open_protocol_information: p::open_protocol_information,
        protocols_per_handle: p::protocols_per_handle,
        locate_handle_buffer: p::locate_handle_buffer,
        locate_protocol: p::locate_protocol,
        install_multiple,
        uninstall_multiple,
        calculate_crc32: services::calculate_crc32,
        copy_mem: services::copy_mem,
        set_mem: services::set_mem,
        create_event_ex: services::create_event_ex,
    }
}

/// Sets the checksum of the table at an address, which starts with a header.
fn seal(s: &mut State, at: Address, size: usize) -> Result<(), Status> {
    let place = at.saturating_add(core::mem::offset_of!(Header, crc32) as u64);
    s.reach.store(place, 0_u32)?;
    let sum = lean_boot_crc32::of(s.reach.bytes(at, size as u64)?);
    s.reach.store(place, sum)
}

/// Makes the tables, in the memory of the runtime part, with a copy of the device tree.
pub(crate) fn make(s: &mut State, tree: &[u8]) -> Result<(), Status> {
    let pages = |size: usize| (size as u64).div_ceil(PAGE);
    let kept = s.system;
    let boot_size = size_of::<BootServices>();
    let boot = s.memory.allocate_pool(Kind::BOOT_DATA, boot_size as u64)?;
    s.memory_attributes = s.memory.allocate_pages(Place::ANY, Kind::BOOT_DATA, 1)?;
    let copy = Kind::ACPI_RECLAIM;
    let copy = s
        .memory
        .allocate_pages(Place::ANY, copy, pages(tree.len()))?;
    s.reach
        .bytes_mut(copy, tree.len() as u64)?
        .copy_from_slice(tree);

    let at = |offset: usize| kept.saturating_add(offset as u64);
    let services = at(core::mem::offset_of!(Tables, runtime));
    let nothing = ConfigurationTable {
        name: Guid([0; 16]),
        table: 0,
    };
    let mut configuration = [nothing; TABLES];
    let told = [
        (DEVICE_TREE_TABLE, copy),
        (RUNTIME_PROPERTIES_TABLE, runtime::properties(kept)),
        (MEMORY_ATTRIBUTES_TABLE, s.memory_attributes),
    ];
    for (to, (name, table)) in configuration.iter_mut().zip(told) {
        *to = ConfigurationTable { name, table };
    }
    let mut vendor = [0; VENDOR.len()];
    for (to, from) in vendor.iter_mut().zip(VENDOR) {
        *to = u16::from(*from);
    }
    let tables = Tables {
        system: SystemTable {
            header: header(SystemTable::SIGNATURE, size_of::<SystemTable>()),
            firmware_vendor: at(core::mem::offset_of!(Tables, vendor)),
            firmware_revision: 0,
            padding: 0,
            // `set_console` fills these in.
            console_in_handle: 0,
            console_in: 0,
            console_out_handle: 0,
            console_out: 0,
            standard_error_handle: 0,
            standard_error: 0,
            runtime_services: services,
            boot_services: boot,
            configuration_count: told.len() as u64,
            configuration_tables: at(core::mem::offset_of!(Tables, configuration)),
        },
        runtime: runtime::services(kept),
        properties: Properties::AFTER,
        configuration,
        vendor,
    };
    s.reach.store(kept, tables)?;
    s.reach.store(boot, boot_services())?;
    runtime::describe(s, s.memory_attributes)?;
    seal(s, boot, boot_size)?;
    seal(s, services, size_of::<RuntimeServices>())?;
    seal(s, kept, size_of::<SystemTable>())
}

/// `InstallConfigurationTable`. An address of 0 takes the table away.
extern "efiapi" fn install_configuration_table(name: Address, table: Address) -> Status {
    serve(|s| {
        let name: Guid = s.reach.load(name)?;
        let mut system: SystemTable = s.reach.load(s.system)?;
        let at = s
            .system
            .saturating_add(core::mem::offset_of!(Tables, configuration) as u64);
        let mut tables = [None; TABLES];
        let count = usize::try_from(system.configuration_count).unwrap_or(TABLES);
        let places = (at..).step_by(size_of::<ConfigurationTable>());
        for (entry, place) in tables.iter_mut().take(count).zip(places.clone()) {
            *entry = Some(s.reach.load::<ConfigurationTable>(place)?);
        }
        let named = |entry: &&mut Option<ConfigurationTable>| {
            entry.as_ref().is_some_and(|t| t.name == name)
        };
        let new = (table != 0).then_some(ConfigurationTable { name, table });
        if let Some(entry) = tables.iter_mut().find(named) {
            *entry = new;
        } else if new.is_none() {
            return Err(Status::NOT_FOUND);
        } else {
            let mut entries = tables.iter_mut();
            let free = entries.find(|entry| entry.is_none());
            *free.ok_or(Status::OUT_OF_RESOURCES)? = new;
        }
        let mut count = 0_u64;
        for (entry, place) in tables.iter().flatten().zip(places) {
            s.reach.store(place, *entry)?;
            count = count.saturating_add(1);
        }
        system.configuration_count = count;
        s.reach.store(s.system, system)?;
        seal(s, s.system, size_of::<SystemTable>())?;
        s.events.signal_group(name);
        Ok(())
    })
}

/// Puts the console into the system table: its handle, and its protocols for input and output.
pub(crate) fn set_console(
    s: &mut State,
    handle: Handle,
    input: Address,
    output: Address,
) -> Result<(), Status> {
    let system: SystemTable = s.reach.load(s.system)?;
    let system = SystemTable {
        console_in_handle: handle,
        console_in: input,
        console_out_handle: handle,
        console_out: output,
        standard_error_handle: handle,
        standard_error: output,
        ..system
    };
    s.reach.store(s.system, system)?;
    seal(s, s.system, size_of::<SystemTable>())
}

/// Takes what is gone after boot services out of the system table.
fn withdraw(s: &mut State) -> Result<(), Status> {
    let system: SystemTable = s.reach.load(s.system)?;
    let system = SystemTable {
        boot_services: 0,
        ..system
    };
    s.reach.store(s.system, system)?;
    set_console(s, 0, 0, 0)
}

/// Ends boot services, if the key is still the map's.
pub(crate) fn exit_boot_services(image: Handle, key: u64) -> Result<(), Status> {
    let current = |s: &State| {
        if s.memory.key() == key {
            Ok(())
        } else {
            Err(Status::INVALID_PARAMETER)
        }
    };
    serve(|s| {
        let id = p::protocol(lean_boot_uefi::protocols::LOADED_IMAGE);
        s.handles
            .find(image, id)
            .map_err(|_| Status::INVALID_PARAMETER)?;
        current(s)?;
        // The functions of this group are told once.
        if !core::mem::replace(&mut s.leaving, true) {
            s.events.signal_group(groups::BEFORE_EXIT_BOOT_SERVICES);
        }
        Ok(())
    })
    .done()?;
    // Those functions may have changed the map. From here on nothing can fail.
    with(|s| {
        s.memory.exit_boot_services(key)?;
        // How full the firmware's tables are, since a boot loader decides that.
        let _ = writeln!(
            Console,
            "boot services end, with {} entries in the memory map, at most {} before, {} regions of small blocks, {} protocols, {} of {} page tables and {} bytes of variables",
            s.memory.count(),
            s.memory.most(),
            s.memory.regions(),
            s.handles.entries().count(),
            s.reach.tables().used(),
            lean_boot_mapping::TABLES,
            s.own.variables.space().used
        );
        s.events.stop_timers();
        time::set_watchdog(s, 0);
        // What was printed is sent first. Waiting for that, and for the devices to let go of
        // their memory, takes the clock.
        terminal::flush(s);
        s.devices.stop();
        if let Some(kept) = &mut s.kept {
            kept.stop();
        }
        s.clock.stop();
        s.events.signal_group(groups::EXIT_BOOT_SERVICES);
        Ok::<_, Status>(())
    })?;
    time::settle();
    crate::processor::mask();
    with(|s| {
        s.ended = true;
        runtime::end(s.own, s.kept.take());
        // Every entry of the map is what the operating system was told.
        let _ = runtime::describe(s, s.memory_attributes);
        let _ = withdraw(s);
    });
    #[cfg(feature = "counted")]
    crate::processor::say_executed("boot services have ended");
    Ok(())
}

// SPDX-License-Identifier: MIT
//! The program's entry, its console and its way to the services.

use core::fmt::{self, Write};
use core::panic::PanicInfo;
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

use lean_boot_uefi::protocols::{LOADED_IMAGE, LoadedImage};
use lean_boot_uefi::tables::{BootServices, RuntimeServices, SystemTable};
use lean_boot_uefi::{Address, Handle, Status};

use crate::{
    child, devices, events, faults, files, handles, images, lasting, leave, memory, moved,
    options as boot_options, packages, secure, tables, variables,
};

static HANDLE: AtomicU64 = AtomicU64::new(0);
static SYSTEM: AtomicU64 = AtomicU64::new(0);
static BOOT: AtomicU64 = AtomicU64::new(0);
static CONSOLE: AtomicU64 = AtomicU64::new(0);
static CHECKS: AtomicU64 = AtomicU64::new(0);
static FAILED: AtomicU64 = AtomicU64::new(0);

/// `EFI_ABORTED`, which the firmware itself never gives.
pub(crate) const ABORTED: Status = Status(1 << 63 | 21);
/// An address that no guest of the tests has memory at.
pub(crate) const NOWHERE: Address = 0x70_0000_0000;

/// What the program is told in its load options.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct Options {
    /// The address of the console's registers.
    pub(crate) console: Address,
    /// What to do.
    pub(crate) part: u64,
    /// Where the file of this program is.
    pub(crate) file: Address,
    /// Its size.
    pub(crate) length: u64,
}

/// Writes to a PL011 at the address that the options gave.
pub(crate) struct Console;

impl Write for Console {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let registers = CONSOLE.load(Relaxed);
        if registers != 0 {
            for byte in text.bytes() {
                write::<u32>(registers, u32::from(byte));
            }
        }
        Ok(())
    }
}

/// The address of a value, for the firmware to read or write.
pub(crate) fn at<T>(value: *const T) -> Address {
    value.expose_provenance() as Address
}

/// Reads a value at an address that a test has good reason to read.
pub(crate) fn read<T: Copy>(at: Address) -> T {
    let from = core::ptr::with_exposed_provenance::<T>(at as usize);
    // SAFETY: the tests read what the firmware gave them or what they wrote themselves.
    unsafe { from.read_volatile() }
}

/// Writes a value to an address that a test has good reason to write.
pub(crate) fn write<T: Copy>(at: Address, value: T) {
    let to = core::ptr::with_exposed_provenance_mut::<T>(at as usize);
    // SAFETY: the tests write to memory the firmware gave them, or to the console.
    unsafe { to.write_volatile(value) }
}

/// This program's handle.
pub(crate) fn handle() -> Handle {
    HANDLE.load(Relaxed)
}

/// The address of the console's registers, which are no memory.
pub(crate) fn console() -> Address {
    CONSOLE.load(Relaxed)
}

/// The system table.
pub(crate) fn system() -> SystemTable {
    read(SYSTEM.load(Relaxed))
}

/// The address of the system table.
pub(crate) fn system_at() -> Address {
    SYSTEM.load(Relaxed)
}

/// The boot services.
pub(crate) fn boot() -> BootServices {
    read(BOOT.load(Relaxed))
}

/// Has the program use the system table at another address.
pub(crate) fn move_system(to: Address) {
    SYSTEM.store(to, Relaxed);
}

/// The runtime services.
pub(crate) fn runtime() -> RuntimeServices {
    read(system().runtime_services)
}

/// Calls a boot service.
macro_rules! call {
    ($name:ident($($argument:expr),* $(,)?)) => {{
        let function = $crate::guest::boot().$name;
        // SAFETY: a good call is as UEFI has it, and a bad one is what the test is about.
        unsafe { function($($argument),*) }
    }};
}
pub(crate) use call;

/// Calls a runtime service.
macro_rules! run {
    ($name:ident($($argument:expr),* $(,)?)) => {{
        let function = $crate::guest::runtime().$name;
        // SAFETY: as for a boot service.
        unsafe { function($($argument),*) }
    }};
}
pub(crate) use run;

/// Compares two values and says where they differ.
macro_rules! same {
    ($left:expr, $right:expr) => {{
        let (left, right) = ($left, $right);
        $crate::guest::count(
            left == right,
            line!(),
            file!(),
            &format_args!("{} is {left:x?}, not {right:x?}", stringify!($left)),
        );
    }};
}
pub(crate) use same;

/// Counts a check, and prints it if it failed.
pub(crate) fn count(good: bool, line: u32, file: &str, what: &fmt::Arguments<'_>) {
    CHECKS.fetch_add(1, Relaxed);
    if !good {
        FAILED.fetch_add(1, Relaxed);
        let _ = writeln!(Console, "FAILED {file}:{line}: {what}");
    }
}

/// Prints how many checks there were. Gives an error if one failed.
pub(crate) fn conclude(name: &str) -> Status {
    let (checks, failed) = (CHECKS.load(Relaxed), FAILED.load(Relaxed));
    let _ = writeln!(Console, "{name}: {checks} checks, {failed} failed");
    if failed == 0 {
        Status::SUCCESS
    } else {
        Status::DEVICE_ERROR
    }
}

/// The options this program was started with.
pub(crate) fn options() -> Option<Options> {
    let mut own = 0;
    let found = call!(handle_protocol(
        handle(),
        at(&LOADED_IMAGE),
        at(&raw mut own)
    ));
    let image = (found == Status::SUCCESS).then(|| read::<LoadedImage>(own))?;
    let whole = image.options_size as usize == size_of::<Options>();
    whole.then(|| read(image.options))
}

/// Where the firmware starts the program.
#[unsafe(no_mangle)]
extern "efiapi" fn efi_main(handle: Handle, table: Address) -> Status {
    HANDLE.store(handle, Relaxed);
    SYSTEM.store(table, Relaxed);
    BOOT.store(system().boot_services, Relaxed);
    let Some(options) = options() else {
        return Status::NOT_FOUND;
    };
    CONSOLE.store(options.console, Relaxed);
    match options.part {
        0 => tables::test(),
        1 => memory::test(),
        2 => events::test(),
        3 => handles::test(),
        4 => images::test(&options),
        5 => devices::disks(),
        6 => devices::console(),
        7 => variables::test(),
        8 => packages::test(),
        9 => leave::test(),
        20 => devices::session(),
        21 => devices::slow(),
        22 => devices::plain(),
        23 => files::test(&options),
        24 => files::damaged(),
        25 => files::failing(),
        26 => boot_options::prepare(&options),
        27 => boot_options::prepare_long(&options),
        28 => boot_options::prepare_linux(),
        29 => moved::test(),
        40 => boot_options::prepare_greedy(),
        41 => memory::set_aside(),
        42 => secure::test::<76>(&options, 0),
        43 => secure::test::<104>(&options, 28),
        44 => lasting::prepare(&options),
        45 => lasting::look(),
        46 => lasting::silent(),
        47 => lasting::without(&options),
        48 => lasting::foreign(false),
        49 => lasting::foreign(true),
        50 => lasting::later(&options),
        51 => lasting::later_silent(),
        52 => lasting::overtaken(),
        53 => lasting::try_later(),
        54 => moved::with_disk(),
        part @ 10..30 => faults::cause(part),
        part => child::run(part),
    }
}

#[panic_handler]
fn panic(info: &PanicInfo<'_>) -> ! {
    let _ = writeln!(Console, "FAILED: {info}");
    // SAFETY: turns the machine off.
    unsafe { (runtime().reset_system)(2, ABORTED, 0, 0) };
    loop {
        core::hint::spin_loop();
    }
}

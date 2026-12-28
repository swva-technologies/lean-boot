// SPDX-License-Identifier: MIT
//! Everything the firmware remembers while boot services run.
//!
//! It is borrowed only with interrupts masked and never across a call out of the firmware,
//! because the function that is called can call back in. [`with`] holds to the first, and
//! stops the machine if the second is ever broken.

#![allow(unsafe_code)]

use core::cell::RefCell;

use lean_boot::events::Events;
use lean_boot::memory::{self, Services};
use lean_boot::opens::{Changes, Uses, Watches};
use lean_boot_handles::Table;
use lean_boot_runtime::Own;

use crate::dates::Dates;
use crate::devices::Devices;
use crate::filesystems::{Buffers, Volumes};
use crate::hii::Packages;
use crate::images::Images;
use crate::kept::Kept;
use crate::pointers::Reach;
use crate::processor;
use crate::time::Clock;

/// The words for the table of handles.
pub(crate) const HANDLE_WORDS: usize = lean_boot_handles::words(lean_boot_handles::ENTRIES);
/// The words for the program loader.
pub(crate) const LOADER_WORDS: usize = lean_boot_loader::words(lean_boot_loader::PARTS);

/// The state.
pub(crate) struct State {
    /// The memory map.
    pub(crate) memory: Services<'static, { memory::WORDS }>,
    /// The key of the memory map that programs were last told about.
    pub(crate) told: u64,
    /// The page tables, and through them the memory of programs.
    pub(crate) reach: Reach,
    /// Handles and protocols.
    pub(crate) handles: Table<'static, HANDLE_WORDS>,
    /// Who uses which protocol.
    pub(crate) uses: Uses,
    /// Who waits for which.
    pub(crate) watches: Watches,
    /// Which handles changed when.
    pub(crate) changes: Changes,
    /// Events and the priority level.
    pub(crate) events: Events,
    /// The clock and the watchdog.
    pub(crate) clock: Clock,
    /// The devices.
    pub(crate) devices: Devices,
    /// Partitions, file systems and files.
    pub(crate) volumes: &'static mut Volumes,
    /// Memory for the work with them.
    pub(crate) buffers: &'static mut Buffers,
    /// Programs.
    pub(crate) images: Images,
    /// The signed list, once it is found to count. Without one, this has no bytes.
    pub(crate) signed: &'static [u8],
    /// What programs show to a person.
    pub(crate) packages: Packages,
    /// Words for the program loader.
    pub(crate) loader: &'static mut [u64; LOADER_WORDS],
    /// What the runtime part keeps, the variables among it.
    pub(crate) own: &'static mut Own,
    /// The disk that keeps them.
    pub(crate) kept: Option<Kept>,
    /// The clock.
    pub(crate) dates: Dates,
    /// The address of the table of memory attributes.
    pub(crate) memory_attributes: u64,
    /// The address of the system table.
    pub(crate) system: u64,
    /// Whether `ExitBootServices` was called with a key that was right at first.
    pub(crate) leaving: bool,
    /// Whether boot services have ended.
    pub(crate) ended: bool,
}

/// The one state, once there is one.
struct Shared(RefCell<Option<State>>);

// SAFETY: there is one processor, and `with` and `begin` borrow the state only while
// interrupts are masked, so nothing runs beside a borrow.
unsafe impl Sync for Shared {}

static STATE: Shared = Shared(RefCell::new(None));

/// Sets the state up, once.
pub(crate) fn begin(state: State) {
    processor::masked(|| {
        if let Ok(mut shared) = STATE.0.try_borrow_mut() {
            *shared = Some(state);
        }
    });
}

/// Does something with the state. Interrupts are masked meanwhile.
pub(crate) fn with<T>(work: impl FnOnce(&mut State) -> T) -> T {
    processor::masked(|| {
        let mut shared = STATE.0.try_borrow_mut();
        match shared.as_deref_mut() {
            Ok(Some(state)) => work(state),
            _ => crate::start::stop("the firmware's state was borrowed twice"),
        }
    })
}

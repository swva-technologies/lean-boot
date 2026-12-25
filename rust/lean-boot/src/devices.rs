// SPDX-License-Identifier: MIT
//! The virtio devices of the machine: finding them, their interrupts, and their end.

use core::fmt::Write;

use lean_boot::events::Events;
use lean_boot::virtio::{self, Bus, console, disk, entropy};
use lean_boot_device::Kind;
use lean_boot_memory::Kind as Memory;
use lean_boot_tree::{Finding, Kind as Found};
use lean_boot_uefi::devices::{BLOCK_IO, RANDOM};
use lean_boot_uefi::protocols::DEVICE_PATH;
use lean_boot_uefi::{Address, Guid, Handle, Status};

use crate::protocols::{install, protocol};
use crate::registers::{Console, Registers};
use crate::shared::{Around, Shared};
use crate::state::State;
use crate::terminal::Terminal;
use crate::{block, processor, random, terminal};

/// The most disks.
const DISKS: usize = 4;
/// The most devices: the disks, a console and a source of entropy.
const MOST: usize = DISKS + 2;
/// The most areas, those of devices that did not start among them.
const AREAS: usize = MOST + 10;

/// A device that programs use.
pub(crate) struct Device<D> {
    /// Its driver.
    pub(crate) driver: D,
    /// Its interrupt.
    interrupt: u32,
    /// The address of its protocol, by which a program names it.
    pub(crate) interface: Address,
}

/// All of them.
pub(crate) struct Devices {
    /// The disks, in the order of the device tree.
    pub(crate) disks: [Option<Device<disk::Disk<Shared>>>; DISKS],
    /// The console.
    pub(crate) console: Option<Device<console::Console<Shared>>>,
    /// The source of entropy.
    pub(crate) entropy: Option<Device<entropy::Entropy<Shared>>>,
    /// What programs see of the console.
    pub(crate) terminal: Terminal,
}

impl Devices {
    /// None yet.
    pub(crate) fn new() -> Self {
        Self {
            disks: [const { None }; DISKS],
            console: None,
            entropy: None,
            terminal: Terminal::new(),
        }
    }

    /// Handles the interrupt of a device. `false` if no device has it.
    pub(crate) fn interrupted(&mut self, number: u32, events: &mut Events) -> bool {
        let mut known = false;
        let mut seen = |interrupt: u32, bus: &mut Shared| {
            if interrupt == number {
                virtio::acknowledge(bus);
                known = true;
            }
        };
        // Whoever waits for a disk or for entropy looks at the queue again after this.
        for disk in self.disks.iter_mut().flatten() {
            seen(disk.interrupt, disk.driver.bus());
        }
        if let Some(entropy) = &mut self.entropy {
            seen(entropy.interrupt, entropy.driver.bus());
        }
        if let Some(console) = &mut self.console {
            seen(console.interrupt, console.driver.bus());
            console.driver.go_on();
            self.listen(events);
        }
        known
    }

    /// Takes what has come in from the console.
    pub(crate) fn listen(&mut self, events: &mut Events) {
        if let Some(console) = &mut self.console {
            let terminal = &mut self.terminal;
            let now = processor::now();
            let mut keys = false;
            console
                .driver
                .collect(|byte| keys |= terminal.byte(byte, now));
            if keys {
                terminal.tell(events);
            }
        }
    }

    /// Resets all devices, so that none touches memory any more.
    pub(crate) fn stop(&mut self) {
        for disk in self.disks.iter_mut().flatten() {
            disk.driver.stop();
        }
        if let Some(console) = &mut self.console {
            console.driver.stop();
        }
        if let Some(entropy) = &mut self.entropy {
            entropy.driver.stop();
        }
    }
}

/// A device's path: a node of the kind that vendors define, with its address, as EDK II has it.
#[repr(C, packed)]
#[derive(Clone, Copy)]
struct Path {
    header: [u8; 4],
    name: Guid,
    base: u64,
    end: [u8; 4],
}
const _: () = assert!(size_of::<Path>() == 32);

impl Path {
    const fn new(base: u64) -> Self {
        Self {
            // A hardware path of a vendor, and its length.
            header: [1, 4, 28, 0],
            name: Guid::new(
                0x837d_ca9e,
                0xe874,
                0x4d82,
                [0xb2, 0x9a, 0x23, 0xfe, 0x0e, 0x23, 0xd1, 0xe2],
            ),
            base,
            end: lean_boot::paths::END_WHOLE,
        }
    }
}

/// Why a device is not used.
enum Refused {
    /// Its place, its interrupt or its number.
    Machine(&'static str),
    /// What it says or does.
    Device(virtio::Problem),
    /// There is no memory for its protocols. Then the firmware cannot start.
    Memory(Status),
}

impl From<&'static str> for Refused {
    fn from(why: &'static str) -> Self {
        Self::Machine(why)
    }
}

impl From<virtio::Problem> for Refused {
    fn from(why: virtio::Problem) -> Self {
        Self::Device(why)
    }
}

impl From<Status> for Refused {
    fn from(status: Status) -> Self {
        Self::Memory(status)
    }
}

/// The areas that devices have, each with its first address and its length.
#[derive(Default)]
struct Areas {
    given: [(u64, u64); AREAS],
    count: usize,
}

/// Finds the devices, starts them, and gives programs their protocols.
///
/// A device that does not work is left out, and the debug console says why. Its area is not used
/// for anything else, since it may not have let go of it.
///
/// # Errors
///
/// There is no memory for the protocols.
pub(crate) fn start(s: &mut State, around: &Around<'_>) -> Result<(), Status> {
    let mut areas = Areas::default();
    for found in around.findings.of(Found::Virtio) {
        let at = found.start;
        let _ = match begin(s, around, &found, &mut areas) {
            Ok(()) => continue,
            Err(Refused::Memory(status)) => return Err(status),
            Err(Refused::Machine(why)) => writeln!(Console, "device at {at:#x} not used: {why}"),
            Err(Refused::Device(why)) => writeln!(Console, "device at {at:#x} not used: {why}"),
        };
    }
    terminal::make(s)
}

/// Starts one device, if it is one of those the firmware has a driver for.
fn begin(
    s: &mut State,
    around: &Around<'_>,
    found: &Finding,
    areas: &mut Areas,
) -> Result<(), Refused> {
    let registers = Registers::map(s.reach.tables(), found).ok_or("its registers do not fit")?;
    let Some(kind) = virtio::kind(|register| registers.read(register)) else {
        return Ok(());
    };
    let free = s.devices.disks.iter().position(Option::is_none);
    let (size, room) = match kind {
        Kind::Disk => (disk::AREA, free.is_some()),
        Kind::Console => (console::AREA, s.devices.console.is_none()),
        Kind::Entropy => (entropy::AREA, s.devices.entropy.is_none()),
    };
    let place = areas.given.get(areas.count).filter(|_| room);
    place.ok_or("there are more of its kind than the firmware uses")?;
    let given = areas.given.get(..areas.count).unwrap_or_default();
    let shared = Shared::new(s, around, found, registers, size, given)?;
    if let Some(place) = areas.given.get_mut(areas.count) {
        *place = (shared.base(), size.into());
        areas.count = areas.count.saturating_add(1);
    }
    let interrupt = u32::try_from(found.interrupt).unwrap_or(0);
    let at = found.start;
    match kind {
        Kind::Disk => {
            let mut driver = disk::Disk::start(shared)?;
            listen(s, found, || driver.stop())?;
            let (blocks, size) = (driver.blocks(), driver.block_size());
            let _ = writeln!(Console, "disk at {at:#x}, {blocks} blocks of {size} bytes");
            let interface = block::make(s, &driver)?;
            name(s, interface, BLOCK_IO, at)?;
            if let Some(disk) = free.and_then(|i| s.devices.disks.get_mut(i)) {
                *disk = Some(Device {
                    driver,
                    interrupt,
                    interface,
                });
            }
        }
        Kind::Console => {
            let mut driver = console::Console::start(shared)?;
            listen(s, found, || driver.stop())?;
            let _ = writeln!(Console, "console at {at:#x}");
            s.devices.console = Some(Device {
                driver,
                interrupt,
                interface: at,
            });
        }
        Kind::Entropy => {
            let mut driver = entropy::Entropy::start(shared)?;
            listen(s, found, || driver.stop())?;
            let _ = writeln!(Console, "entropy at {at:#x}");
            let interface = random::make(s)?;
            name(s, interface, RANDOM, at)?;
            s.devices.entropy = Some(Device {
                driver,
                interrupt,
                interface,
            });
        }
    }
    Ok(())
}

/// Lets the interrupt of a device through, or stops the device.
fn listen(s: &mut State, found: &Finding, stop: impl FnOnce()) -> Result<(), Refused> {
    let number = u32::try_from(found.interrupt).unwrap_or(0);
    if s.clock.interrupts().enable(number, found.flag) {
        return Ok(());
    }
    stop();
    Err(Refused::Machine("its interrupt does not work"))
}

/// Makes a handle with a protocol and the device path of a device.
pub(crate) fn name(
    s: &mut State,
    interface: Address,
    guid: Guid,
    base: u64,
) -> Result<Handle, Status> {
    let handle = install(s, None, protocol(guid), interface)?;
    let path = publish(s, Path::new(base))?;
    install(s, Some(handle), protocol(DEVICE_PATH), path)
}

/// Puts something into memory of its own, where programs find it.
pub(crate) fn publish<T: Copy>(s: &mut State, value: T) -> Result<Address, Status> {
    let size = size_of::<T>() as u64;
    let at = s.memory.allocate_pool(Memory::BOOT_DATA, size)?;
    s.reach.store(at, value)?;
    Ok(at)
}

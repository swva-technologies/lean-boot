// SPDX-License-Identifier: MIT
//! Which devices the firmware uses, and the order in which it maps what the device tree
//! describes. What may be mapped, and how, is for the core of `lean-boot-mapping` to say.

use core::fmt;
use core::ops::Range;

use lean_boot_mapping::{PAGE, Refusal, Tables};
use lean_boot_tree::{Finding, Findings, Kind};

/// Why the firmware cannot start on this machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Problem {
    /// The bytes at the address in `x0` do not begin as a device tree does.
    NoTree,
    /// The device tree is refused.
    Tree(lean_boot_tree::Refusal),
    /// The firmware is not all in RAM that may be used.
    ImageOutsideRam,
    /// The device tree is not all in RAM that may be used, or is inside the firmware.
    TreeOutsideRam,
    /// The registers of a device are inside RAM or the firmware.
    DeviceInRam,
    /// There is no GICv2, or no timer that uses it.
    NoInterrupts,
    /// A range cannot be mapped.
    Map(Refusal),
    /// The memory map is refused.
    Memory(lean_boot_memory::Refusal),
}

impl fmt::Display for Problem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::NoTree => "x0 does not hold the address of a device tree",
            Self::Tree(lean_boot_tree::Refusal::Malformed) => "the device tree is malformed",
            Self::Tree(lean_boot_tree::Refusal::Full) => "the device tree describes too much",
            Self::ImageOutsideRam => "the firmware is not all in usable RAM",
            Self::TreeOutsideRam => "the device tree is not all in usable RAM",
            Self::DeviceInRam => "the registers of a device are inside RAM",
            Self::NoInterrupts => "there is no usable GICv2, or no timer",
            Self::Map(Refusal::Range) => "an address needs more than 39 bits",
            Self::Map(Refusal::Full) => "the memory is in too many pieces to map",
            Self::Map(_) => "the page tables refuse a call",
            Self::Memory(lean_boot_memory::Refusal::OutOfResources) => {
                "the memory is in too many pieces to keep"
            }
            Self::Memory(_) => "ranges of RAM overlap",
        })
    }
}

impl From<Refusal> for Problem {
    fn from(refusal: Refusal) -> Self {
        match refusal {
            Refusal::Firmware => Self::ImageOutsideRam,
            Refusal::Tree => Self::TreeOutsideRam,
            Refusal::InRam => Self::DeviceInRam,
            other => Self::Map(other),
        }
    }
}

/// Tells the tables of all RAM. After a refusal it goes on, so that all of it is known when the
/// console is looked for.
///
/// # Errors
///
/// A range was refused.
pub fn tell(tables: &mut Tables<'_>, findings: &Findings<'_>) -> Result<(), Problem> {
    let mut told = Ok(());
    for memory in findings.of(Kind::Memory) {
        told = told.and(tables.ram(memory.start, memory.length));
    }
    Ok(told?)
}

/// Maps the firmware and the device tree in the RAM that was told, without what nobody may map.
///
/// # Errors
///
/// They are not in RAM, or the memory is in too many pieces.
pub fn place(
    tables: &mut Tables<'_>,
    findings: &Findings<'_>,
    tree: &Range<u64>,
) -> Result<(), Problem> {
    for hidden in findings.of(Kind::Unmapped) {
        tables.hide(hidden.start, hidden.length)?;
    }
    Ok(tables.place(tree.start, tree.end.saturating_sub(tree.start))?)
}

/// The bytes of a PL011's registers up to the end of the last one the firmware uses.
pub const CONSOLE_EXTENT: u64 = 0x34;

/// The registers of the first PL011, if they are apart from all RAM and hold all that the
/// firmware uses. It can be used before anything is mapped.
#[must_use]
pub fn console(tables: &mut Tables<'_>, findings: &Findings<'_>) -> Option<Finding> {
    let found = findings.of(Kind::Uart).next()?;
    let apart = tables.apart(found.start, found.length, CONSOLE_EXTENT, 4);
    apart.then_some(found)
}

/// Maps the registers of the console.
///
/// # Errors
///
/// They cannot be mapped.
pub fn map_console(tables: &mut Tables<'_>, found: &Finding) -> Result<(), Problem> {
    Ok(tables.device(found.start, found.length, CONSOLE_EXTENT, 4)?)
}

/// The bytes of a GICv2 distributor's registers up to the end of the last one the firmware
/// uses.
pub const DISTRIBUTOR_EXTENT: u64 = 0xd00;
/// The same, of its interface to a processor.
pub const INTERFACE_EXTENT: u64 = 0x14;

/// The bytes of a PL031's registers up to the end of the last one the firmware uses.
pub const CLOCK_EXTENT: u64 = 0x10;

/// The interrupt controller, and the number of the timer's interrupt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interrupts {
    /// The address of the distributor's registers.
    pub distributor: u64,
    /// The address of the registers of its interface to a processor.
    pub interface: u64,
    /// The interrupt of the virtual timer.
    pub timer: u32,
}

/// Maps the first interrupt controller of the tree, and finds the timer's interrupt. It is one
/// that each processor has of its own, as a timer's is.
///
/// # Errors
///
/// One of them is missing or has too few registers, or they cannot be mapped.
pub fn interrupts(tables: &mut Tables<'_>, findings: &Findings<'_>) -> Result<Interrupts, Problem> {
    let timer = findings.of(Kind::Timer).next();
    let timer = timer.and_then(|t| u32::try_from(t.interrupt).ok());
    let timer = timer.filter(|timer| (16..32).contains(timer));
    let timer = timer.ok_or(Problem::NoInterrupts)?;
    let mut map = |kind, extent| {
        let found = findings.of(kind).next().ok_or(Problem::NoInterrupts)?;
        match tables.device(found.start, found.length, extent, PAGE) {
            Ok(()) => Ok(found.start),
            Err(Refusal::Unfit) => Err(Problem::NoInterrupts),
            Err(refusal) => Err(refusal.into()),
        }
    };
    Ok(Interrupts {
        distributor: map(Kind::Distributor, DISTRIBUTOR_EXTENT)?,
        interface: map(Kind::CpuInterface, INTERFACE_EXTENT)?,
        timer,
    })
}

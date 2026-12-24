// SPDX-License-Identifier: MIT
//! What the firmware maps, from what the device tree describes.

use core::fmt;
use core::ops::Range;

use lean_boot_tree::{Finding, Findings, Kind};

use crate::tables::{Access, PAGE, Refusal, Tables};

/// Where the parts of the firmware are. Every boundary is that of a page.
#[derive(Clone, Debug)]
pub struct Image {
    /// All of it, with what it zeroes and its stacks.
    pub whole: Range<u64>,
    /// Its code.
    pub code: Range<u64>,
    /// Its constants.
    pub constants: Range<u64>,
    /// The page below the stack, which stays out of the map.
    pub guard: Range<u64>,
}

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
    /// The registers of a device are inside RAM.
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
            Self::Memory(lean_boot_memory::Refusal::OutOfResources) => {
                "the memory is in too many pieces to keep"
            }
            Self::Memory(_) => "ranges of RAM overlap",
        })
    }
}

impl From<Refusal> for Problem {
    fn from(refusal: Refusal) -> Self {
        Self::Map(refusal)
    }
}

/// The addresses of a finding, from its first to the one past its last. The reader has
/// shown that they do not wrap, but one past the last address there is does not fit.
fn range(finding: &Finding) -> Range<u64> {
    finding.start..finding.start.saturating_add(finding.length)
}

/// The whole pages inside a range.
fn inside(range: Range<u64>) -> Range<u64> {
    let start = range.start.checked_next_multiple_of(PAGE);
    start.unwrap_or(u64::MAX)..range.end & !PAGE.wrapping_sub(1)
}

/// The whole pages a range touches.
fn around(range: Range<u64>) -> Range<u64> {
    let end = range.end.checked_next_multiple_of(PAGE);
    range.start & !PAGE.wrapping_sub(1)..end.unwrap_or(u64::MAX)
}

/// Whether two ranges share an address.
#[must_use]
pub fn overlap(a: &Range<u64>, b: &Range<u64>) -> bool {
    a.start < b.end && b.start < a.end
}

/// The bytes of a PL011's registers up to the end of the last one the firmware uses.
pub const CONSOLE_EXTENT: u64 = 0x34;

/// The registers of the first PL011, if the tree gives it all that the firmware uses, and
/// they touch no RAM the tree describes and not the firmware. It can be used before anything is mapped.
#[must_use]
pub fn console(findings: &Findings<'_>, image: &Image) -> Option<Range<u64>> {
    let registers = range(&findings.of(Kind::Uart).next()?);
    let pages = around(registers.clone());
    let clear = !overlap(&pages, &image.whole)
        && !findings
            .of(Kind::Memory)
            .any(|memory| overlap(&pages, &range(&memory)));
    let holds = registers.end.saturating_sub(registers.start) >= CONSOLE_EXTENT;
    (clear && holds && registers.start.is_multiple_of(4)).then_some(registers)
}

/// The bytes of a GICv2 distributor's registers up to the end of the last one the firmware
/// uses.
pub const DISTRIBUTOR_EXTENT: u64 = 0x420;
/// The same, of its interface to a processor.
pub const INTERFACE_EXTENT: u64 = 0x14;

/// The interrupt controller, and the number of the timer's interrupt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interrupts {
    /// The registers of the distributor.
    pub distributor: Range<u64>,
    /// The registers of its interface to a processor.
    pub interface: Range<u64>,
    /// The interrupt of the virtual timer.
    pub timer: u32,
}

/// The first interrupt controller and timer of the tree. The interrupt is one that each
/// processor has of its own, as a timer's is.
///
/// # Errors
///
/// One of them is missing, or has too few registers. [`map_device`] looks at where they are.
pub fn interrupts(findings: &Findings<'_>) -> Result<Interrupts, Problem> {
    let registers = |kind, extent| {
        let registers = range(&findings.of(kind).next()?);
        let holds = registers.end.saturating_sub(registers.start) >= extent;
        (holds && registers.start.is_multiple_of(PAGE)).then_some(registers)
    };
    let timer = findings.of(Kind::Timer).next();
    let timer = timer.and_then(|t| u32::try_from(t.interrupt).ok());
    let found = (
        registers(Kind::Distributor, DISTRIBUTOR_EXTENT),
        registers(Kind::CpuInterface, INTERFACE_EXTENT),
        timer.filter(|timer| (16..32).contains(timer)),
    );
    let (Some(distributor), Some(interface), Some(timer)) = found else {
        return Err(Problem::NoInterrupts);
    };
    Ok(Interrupts {
        distributor,
        interface,
        timer,
    })
}

/// Maps RAM and the firmware. RAM is data, but for ranges that nobody may map; a page that
/// is only partly RAM is left out. The firmware's code and constants cannot be written, and
/// nothing but its code can be executed.
pub fn map(
    tables: &mut Tables<'_>,
    findings: &Findings<'_>,
    tree: &Range<u64>,
    image: &Image,
) -> Result<(), Problem> {
    for memory in findings.of(Kind::Memory) {
        let pages = inside(range(&memory));
        if !pages.is_empty() {
            tables.set(pages.start, pages.end, Some(Access::Data))?;
        }
    }
    for hidden in findings.of(Kind::Unmapped) {
        // What cannot be mapped need not be taken out.
        let pages = around(range(&hidden));
        let end = pages.end.min(crate::tables::LIMIT);
        tables.set(pages.start.min(end), end, None)?;
    }
    if !tables.all(image.whole.start, image.whole.end, Some(Access::Data)) {
        return Err(Problem::ImageOutsideRam);
    }
    if !tables.all(tree.start, tree.end, Some(Access::Data)) || overlap(tree, &image.whole) {
        return Err(Problem::TreeOutsideRam);
    }
    let Image {
        code,
        constants,
        guard,
        ..
    } = image;
    tables.set(code.start, code.end, Some(Access::Code))?;
    tables.set(constants.start, constants.end, Some(Access::Constants))?;
    tables.set(guard.start, guard.end, None)?;
    Ok(())
}

/// Maps the registers of a device, which must not be in anything mapped as RAM.
pub fn map_device(tables: &mut Tables<'_>, registers: &Range<u64>) -> Result<(), Problem> {
    let pages = around(registers.clone());
    if pages.end > crate::tables::LIMIT {
        return Err(Problem::Map(Refusal::Range));
    }
    let mut page = pages.start;
    while page < pages.end {
        if !matches!(tables.access(page), None | Some(Access::Device)) {
            return Err(Problem::DeviceInRam);
        }
        page = page.saturating_add(PAGE);
    }
    Ok(tables.set(pages.start, pages.end, Some(Access::Device))?)
}

// SPDX-License-Identifier: MIT
//! The device tree reader written directly in Rust. It exists only to be compared with
//! the proved one, in answers and in instructions; nothing else may use it.

use lean_boot_tree::{Finding, Kind, Refusal};

/// A range of the tree: where it starts and how long it is.
type Span = (usize, usize);

/// The properties the reader knows, in the order of their slots.
const NAMES: [&[u8]; 14] = [
    b"reg\0",
    b"status\0",
    b"interrupts\0",
    b"compatible\0",
    b"device_type\0",
    b"#address-cells\0",
    b"#size-cells\0",
    b"method\0",
    b"memory-region\0",
    b"phandle\0",
    b"no-map\0",
    b"dma-ranges\0",
    b"interconnects\0",
    b"interconnect-names\0",
];
const REG: usize = 0;
const STATUS: usize = 1;
const INTERRUPTS: usize = 2;
const COMPATIBLE: usize = 3;
const DEVICE_TYPE: usize = 4;
const ADDRESS_CELLS: usize = 5;
const SIZE_CELLS: usize = 6;
const METHOD: usize = 7;
const MEMORY_REGION: usize = 8;
const PHANDLE: usize = 9;
const NO_MAP: usize = 10;
const DMA_RANGES: usize = 11;
const INTERCONNECTS: usize = 12;
const INTERCONNECT_NAMES: usize = 13;

/// The devices the firmware uses.
const DEVICES: [(&[u8], Kind); 7] = [
    (b"virtio,mmio\0", Kind::Virtio),
    (b"arm,pl011\0", Kind::Uart),
    (b"arm,pl031\0", Kind::Clock),
    (b"arm,psci-1.0\0", Kind::Psci),
    (b"arm,armv8-timer\0", Kind::Timer),
    (b"arm,cortex-a15-gic\0", Kind::Distributor),
    (b"arm,gic-400\0", Kind::Distributor),
];

/// The properties of the innermost node.
type Slots = [Option<Span>; NAMES.len()];

/// The findings so far.
struct Out<'o> {
    found: &'o mut [Finding],
    count: usize,
}

impl Out<'_> {
    fn add(&mut self, finding: Finding) -> Result<(), Refusal> {
        *self.found.get_mut(self.count).ok_or(Refusal::Full)? = finding;
        self.count = self.count.wrapping_add(1);
        Ok(())
    }

    fn place(&mut self, finding: Finding) -> Result<(), Refusal> {
        if finding.length == 0 {
            return Ok(());
        }
        // The last address may be the last there is.
        match finding.start.checked_add(finding.length) {
            None if finding.start.wrapping_add(finding.length) != 0 => Err(Refusal::Malformed),
            _ => self.add(finding),
        }
    }
}

/// The part of the tree the header calls valid.
#[derive(Clone, Copy)]
struct Tree<'t>(&'t [u8]);

impl<'t> Tree<'t> {
    fn bytes(self, (start, length): Span) -> &'t [u8] {
        let rest = self.0.get(start..).unwrap_or(&[]);
        rest.get(..length).unwrap_or(&[])
    }

    fn cell(self, at: usize) -> u32 {
        let rest = self.0.get(at..).and_then(|rest| rest.first_chunk());
        rest.map_or(0, |b| u32::from_be_bytes(*b))
    }

    fn wide(self, at: usize, cells: usize) -> u64 {
        if cells == 1 {
            return self.cell(at).into();
        }
        let rest = self.0.get(at..).and_then(|rest| rest.first_chunk());
        rest.map_or(0, |b| u64::from_be_bytes(*b))
    }

    fn number(self, slot: Option<Span>, absent: u32) -> Result<u32, Refusal> {
        match slot {
            None => Ok(absent),
            Some((at, 4)) => Ok(self.cell(at)),
            Some(_) => Err(Refusal::Malformed),
        }
    }

    fn cells(self, slots: &Slots) -> Option<(usize, usize)> {
        let one_or_two = |slot, absent| match self.number(slot, absent) {
            Ok(1) => Some(1),
            Ok(2) => Some(2),
            _ => None,
        };
        let address = one_or_two(slots[ADDRESS_CELLS], 2)?;
        Some((address, one_or_two(slots[SIZE_CELLS], 1)?))
    }

    fn in_use(self, slots: &Slots) -> bool {
        slots[STATUS].is_none_or(|v| matches!(self.bytes(v), b"okay\0" | b"ok\0"))
    }

    fn is_kept(self, slots: &Slots) -> bool {
        slots[STATUS].is_some_and(|v| self.bytes(v) == b"reserved\0")
    }

    /// The first text of a list that `known` holds.
    fn first_known(self, list: Span, known: &[(&[u8], Kind)]) -> Option<Kind> {
        let mut rest = self.bytes(list);
        while !rest.is_empty() {
            if let Some((_, kind)) = known.iter().find(|(text, _)| rest.starts_with(text)) {
                return Some(*kind);
            }
            let zero = rest.iter().position(|&b| b == 0)?;
            rest = rest.get(zero.wrapping_add(1)..)?;
        }
        None
    }

    fn interrupt(self, slots: &Slots, entry: usize) -> Result<(u64, bool), Refusal> {
        let (at, length) = slots[INTERRUPTS].ok_or(Refusal::Malformed)?;
        let skip = entry.wrapping_mul(12);
        if length < skip.wrapping_add(12) {
            return Err(Refusal::Malformed);
        }
        let at = at.wrapping_add(skip);
        let number = u64::from(self.cell(at.wrapping_add(4)));
        let edge = self.cell(at.wrapping_add(8)) & 3 != 0;
        match self.cell(at) {
            0 if number < 988 => Ok((number.wrapping_add(32), edge)),
            1 if number < 16 => Ok((number.wrapping_add(16), edge)),
            _ => Err(Refusal::Malformed),
        }
    }

    /// Adds a finding for each range of use in `reg`.
    fn place_all(
        self,
        slots: &Slots,
        cells: Option<(usize, usize)>,
        mut finding: Finding,
        out: &mut Out<'_>,
    ) -> Result<(), Refusal> {
        let Some((start, length)) = slots[REG] else {
            return Ok(());
        };
        let (address, size) = cells.ok_or(Refusal::Malformed)?;
        let entry = address.wrapping_add(size).wrapping_mul(4);
        if length.checked_rem(entry) != Some(0) {
            return Err(Refusal::Malformed);
        }
        for i in 0..length.checked_div(entry).unwrap_or(0) {
            let at = start.wrapping_add(i.wrapping_mul(entry));
            finding.start = self.wide(at, address);
            finding.length = self.wide(at.wrapping_add(address.wrapping_mul(4)), size);
            out.place(finding.clone())?;
            finding.kind = match finding.kind {
                Kind::Memory | Kind::Reserved | Kind::Unmapped | Kind::Pool => finding.kind,
                Kind::Distributor => Kind::CpuInterface,
                _ => return Ok(()),
            };
        }
        Ok(())
    }

    /// The handle of the pool or the window that a virtio device must use, or 0.
    fn shared(self, slots: &Slots) -> Result<u32, Refusal> {
        if slots[MEMORY_REGION].is_some() {
            return self.number(slots[MEMORY_REGION], 0);
        }
        let Some(names) = slots[INTERCONNECT_NAMES] else {
            return Ok(0);
        };
        match slots[INTERCONNECTS] {
            Some((at, 4..)) if self.bytes(names).starts_with(b"dma-mem\0") => {
                let handle = self.cell(at);
                (handle != 0).then_some(handle).ok_or(Refusal::Malformed)
            }
            _ => Err(Refusal::Malformed),
        }
    }

    /// Adds the windows of a child of the root.
    fn windows(
        self,
        name: Span,
        slots: &Slots,
        root: Option<(usize, usize)>,
        out: &mut Out<'_>,
    ) -> Result<(), Refusal> {
        let handle = self.number(slots[PHANDLE], 0).unwrap_or(0);
        let (Some((start, length)), Some((address, _)), Some((lead, size))) =
            (slots[DMA_RANGES], root, self.cells(slots))
        else {
            return Ok(());
        };
        if handle == 0 {
            return Ok(());
        }
        let entry = lead
            .wrapping_add(address)
            .wrapping_add(size)
            .wrapping_mul(4);
        if length.checked_rem(entry) != Some(0) {
            return Err(Refusal::Malformed);
        }
        let mut finding = blank(Kind::Window, name);
        finding.link = handle.into();
        for i in 0..length.checked_div(entry).unwrap_or(0) {
            let seen = start.wrapping_add(i.wrapping_mul(entry));
            let at = seen.wrapping_add(lead.wrapping_mul(4));
            finding.start = self.wide(at, address);
            finding.length = self.wide(at.wrapping_add(address.wrapping_mul(4)), size);
            // Devices get the addresses that the processor uses.
            if self.wide(seen, lead) == finding.start {
                out.place(finding.clone())?;
            }
        }
        Ok(())
    }

    /// Adds what a child of the root describes.
    fn describe(
        self,
        name: Span,
        slots: &Slots,
        cells: Option<(usize, usize)>,
        out: &mut Out<'_>,
    ) -> Result<(), Refusal> {
        let used = self.in_use(slots);
        if !used && !self.is_kept(slots) {
            return Ok(());
        }
        let kind = if slots[DEVICE_TYPE].is_some_and(|v| self.bytes(v) == b"memory\0") {
            Kind::Memory
        } else {
            let known = slots[COMPATIBLE].and_then(|list| self.first_known(list, &DEVICES));
            match known {
                Some(kind) => kind,
                None if used => return self.windows(name, slots, cells, out),
                None => return Ok(()),
            }
        };
        if !used {
            if kind != Kind::Virtio {
                return Ok(());
            }
            let mut finding = blank(Kind::Kept, name);
            finding.link = self.shared(slots)?.into();
            return self.place_all(slots, cells, finding, out);
        }
        let mut finding = blank(kind, name);
        match kind {
            Kind::Timer => {
                (finding.interrupt, finding.flag) = self.interrupt(slots, 2)?;
                return out.add(finding);
            }
            Kind::Psci => {
                finding.flag = match slots[METHOD].map(|v| self.bytes(v)) {
                    Some(b"hvc\0") => false,
                    Some(b"smc\0") => true,
                    _ => return Err(Refusal::Malformed),
                };
                return out.add(finding);
            }
            Kind::Virtio => {
                (finding.interrupt, finding.flag) = self.interrupt(slots, 0)?;
                finding.link = self.shared(slots)?.into();
            }
            _ => {}
        }
        self.place_all(slots, cells, finding, out)
    }

    /// Adds what a child of `/reserved-memory` describes.
    fn reserve(
        self,
        name: Span,
        slots: &Slots,
        cells: Option<(usize, usize)>,
        out: &mut Out<'_>,
    ) -> Result<(), Refusal> {
        if !self.in_use(slots) {
            return Ok(());
        }
        let handle = self.number(slots[PHANDLE], 0)?;
        const POOL: [(&[u8], Kind); 1] = [(b"restricted-dma-pool\0", Kind::Pool)];
        let kind = if slots[NO_MAP].is_some() {
            Kind::Unmapped
        } else {
            let pool = slots[COMPATIBLE].and_then(|list| self.first_known(list, &POOL));
            pool.unwrap_or(Kind::Reserved)
        };
        let mut finding = blank(kind, name);
        finding.link = handle.into();
        self.place_all(slots, cells, finding, out)
    }
}

/// A finding with no addresses.
fn blank(kind: Kind, (start, length): Span) -> Finding {
    Finding {
        kind,
        name: wide(start)..wide(start.wrapping_add(length)),
        start: 0,
        length: 0,
        interrupt: 0,
        flag: false,
        link: 0,
    }
}

/// A size as 64 bits.
fn wide(size: usize) -> u64 {
    u64::try_from(size).unwrap_or(u64::MAX)
}

/// The next multiple of 4.
fn align(at: usize) -> usize {
    at.wrapping_add(3) & !3
}

/// Reads a tree into `found` and returns how many findings there are.
#[inline(never)]
pub(crate) fn read(bytes: &[u8], found: &mut [Finding]) -> Result<usize, Refusal> {
    const BAD: Refusal = Refusal::Malformed;
    let size = bytes
        .first_chunk()
        .and_then(|first| lean_boot_tree_size(*first))
        .ok_or(BAD)?;
    let tree = Tree(bytes.get(..size).ok_or(BAD)?);
    if tree.0.len() < 40 {
        return Err(BAD);
    }
    let field = |at| usize::try_from(tree.cell(at)).unwrap_or(usize::MAX);
    let (at, reserved, strings) = (field(8), field(16), field(12));
    let stop = at
        .checked_add(field(36))
        .filter(|&stop| stop <= size)
        .ok_or(BAD)?;
    let end = strings
        .checked_add(field(32))
        .filter(|&end| end <= size)
        .ok_or(BAD)?;
    if tree.cell(20) < 17 || tree.cell(24) > 17 || reserved & 7 != 0 || at & 3 != 0 || at < 40 {
        return Err(BAD);
    }
    let strings = tree.0.get(strings..end).ok_or(BAD)?;
    let mut out = Out { found, count: 0 };

    let mut p = reserved;
    loop {
        if size < p.wrapping_add(16) {
            return Err(BAD);
        }
        let mut finding = blank(Kind::Reserved, (0, 0));
        finding.start = tree.wide(p, 2);
        finding.length = tree.wide(p.wrapping_add(8), 2);
        if finding.start == 0 && finding.length == 0 {
            break;
        }
        out.place(finding)?;
        p = p.wrapping_add(16);
    }
    walk(tree, strings, (at, stop), &mut out)?;
    Ok(out.count)
}

/// The same test as the linked core's, of the first eight bytes.
fn lean_boot_tree_size(first: [u8; 8]) -> Option<usize> {
    let [a, b, c, d, size @ ..] = first;
    let size = u32::from_be_bytes(size);
    let good = u32::from_be_bytes([a, b, c, d]) == 0xd00d_feed && (40..=0x20_0000).contains(&size);
    good.then_some(size)
        .and_then(|size| usize::try_from(size).ok())
}

/// Reads the structure block.
fn walk(
    tree: Tree<'_>,
    strings: &[u8],
    (mut p, stop): (usize, usize),
    out: &mut Out<'_>,
) -> Result<(), Refusal> {
    const BAD: Refusal = Refusal::Malformed;
    let mut depth = 0_usize;
    let mut reading = false;
    let mut name = (0, 0);
    let mut slots: Slots = [None; NAMES.len()];
    let mut root = None;
    let mut inner = None;
    let mut is_reserved = false;
    loop {
        if stop < p.wrapping_add(4) {
            return Err(BAD);
        }
        let token = tree.cell(p);
        p = p.wrapping_add(4);
        match token {
            3 => {
                if !reading || stop < p.wrapping_add(8) {
                    return Err(BAD);
                }
                let length = usize::try_from(tree.cell(p)).unwrap_or(usize::MAX);
                let named = usize::try_from(tree.cell(p.wrapping_add(4))).unwrap_or(usize::MAX);
                p = p.wrapping_add(8);
                if stop < p.saturating_add(length) {
                    return Err(BAD);
                }
                if depth <= 3
                    && let Some(text) = strings.get(named..)
                    && let Some(k) = NAMES.iter().position(|known| text.starts_with(known))
                    && let Some(slot) = slots.get_mut(k)
                {
                    slot.get_or_insert((p, length));
                }
                p = align(p.wrapping_add(length));
                continue;
            }
            4 => continue,
            1 | 2 => {}
            _ => return Err(BAD),
        }
        let mut next = (0, 0);
        if token == 1 {
            let rest = tree.0.get(p..stop).ok_or(BAD)?;
            next = (p, rest.iter().position(|&b| b == 0).ok_or(BAD)?);
        } else if depth == 0 {
            return Err(BAD);
        }
        if reading {
            match depth {
                1 => root = tree.cells(&slots),
                2 => {
                    inner = tree.cells(&slots);
                    is_reserved = tree.bytes(name) == b"reserved-memory";
                    tree.describe(name, &slots, root, out)?;
                }
                3 if is_reserved => tree.reserve(name, &slots, inner, out)?,
                _ => {}
            }
        }
        if token == 1 {
            depth = depth.wrapping_add(1);
            reading = true;
            name = next;
            slots = [None; NAMES.len()];
            p = align(p.wrapping_add(next.1).wrapping_add(1));
        } else {
            depth = depth.wrapping_sub(1);
            reading = false;
            if depth == 0 {
                return Ok(());
            }
        }
    }
}

// SPDX-License-Identifier: MIT
//! Disks (section 5.2), with several requests at a time.
//!
//! Data is copied in and out of the area. So a program sees what the device wrote before it said
//! that it was done, and the device never sees the program's memory.

use lean_boot_device::{Disk as Shape, Features, Kind, Refusal, whole};
use lean_boot_queue::{Received, words};

use super::{
    Bus, PAGE, Problem, Progress, Ring, SPARE, begin, configuration, negotiate, reset, set_up,
};

/// How many requests the device works on at a time.
const AT_ONCE: usize = 4;
/// The most bytes of data in one.
const ROOM: u32 = 1 << 16;
/// The bytes of the area: a page for the queue, and the room for the data.
pub const AREA: u32 = PAGE + 4 * ROOM;
/// The bytes of the least area, for one request at a time.
pub const SMALL: u32 = PAGE + ROOM;
const _: () = assert!(AT_ONCE == 4);

/// The bytes of a request's header: its type, and the first sector.
const HEADER: u32 = 16;
/// The bytes from one header to the next. The status is between them.
const EACH: u32 = 32;
/// The types of requests: `VIRTIO_BLK_T_IN`, `_OUT` and `_FLUSH`.
const READ: u32 = 0;
const WRITE: u32 = 1;
const FLUSH: u32 = 4;

/// A disk has failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Broken;

/// What to do with a disk.
#[derive(Debug)]
pub enum Work<'d> {
    /// Fill this with what the disk holds.
    Read(&'d mut [u8]),
    /// Write this to the disk.
    Write(&'d [u8]),
    /// Make everything that was written last.
    Flush,
}

/// How far a piece of work is.
#[derive(Clone, Copy, Debug)]
pub struct Transfer {
    /// The first block.
    first: u64,
    /// How many bytes were asked for.
    asked: u64,
    /// Whether everything was asked for.
    all: bool,
    /// Whether the device has failed to do a part.
    bad: bool,
    /// How many requests the device was done with.
    completed: u64,
}

impl Transfer {
    /// Work from a block on. Whether it is on the disk was checked with [`Disk::check`].
    #[must_use]
    pub const fn new(first: u64) -> Self {
        Self {
            first,
            asked: 0,
            all: false,
            bad: false,
            completed: 0,
        }
    }

    /// How many requests the device was done with. If this goes up, it still works.
    #[must_use]
    pub const fn completed(&self) -> u64 {
        self.completed
    }
}

/// A queue with no more words than these requests need. The runtime part has a disk on its stack, which
/// is an operating system's and may be small.
type Queue = Ring<{ words(AT_ONCE) }>;

/// A request that the device has.
#[derive(Clone, Copy, Debug)]
struct Flight {
    ticket: u64,
    /// Where its data belongs in that of the transfer.
    offset: u64,
    /// How much of it there is.
    bytes: u32,
    /// How many bytes the device is to write.
    writable: u32,
}

/// A disk.
pub struct Disk<B> {
    bus: B,
    /// Gone after the device has failed, until it is started again.
    ring: Option<Queue>,
    features: Features,
    shape: Shape,
    flights: [Option<Flight>; AT_ONCE],
    /// Whether the device is asked for interrupts.
    interrupts: bool,
}

impl<B: Bus> Disk<B> {
    /// Starts a disk whose area has [`SMALL`] bytes or more. It works on several requests at a time if
    /// there is room for their data, which there is with [`AREA`] bytes. Without `interrupts` it is
    /// asked for none, and somebody has to look when it is done.
    ///
    /// # Errors
    ///
    /// The device cannot be used.
    pub fn start(mut bus: B, interrupts: bool) -> Result<Self, Problem> {
        let work = |bus: &mut B| Self::begin(bus, interrupts);
        let (features, shape, ring) = set_up(&mut bus, work)?;
        Ok(Self {
            interrupts,
            bus,
            ring: Some(ring),
            features,
            shape,
            flights: [None; AT_ONCE],
        })
    }

    fn begin(bus: &mut B, interrupts: bool) -> Result<(Features, Shape, Queue), Problem> {
        let features = negotiate(bus, Kind::Disk)?;
        // The capacity, the largest buffer and the block size.
        let [low, high, most, block] = configuration(bus, [0, 4, 8, 20])?;
        let sectors = u64::from(high) << 32 | u64::from(low);
        let shape = Shape::of(features, sectors, most, block, ROOM.into());
        let shape = shape.ok_or(Problem::Shape)?;
        if bus.size() < SMALL {
            return Err(Problem::Shape);
        }
        bus.clear(0, bus.size().min(AREA));
        let ring = Ring::start(bus, 0, 0, interrupts)?;
        begin(bus);
        Ok((features, shape, ring))
    }

    /// Resets the device and starts it again.
    ///
    /// # Errors
    ///
    /// It cannot be used, or is not the same disk any more.
    pub fn restart(&mut self) -> Result<(), Problem> {
        self.ring = None;
        self.flights = [None; AT_ONCE];
        let interrupts = self.interrupts;
        let (features, shape, ring) = set_up(&mut self.bus, |bus| {
            let new = Self::begin(bus, interrupts)?;
            if (new.0, new.1) != (self.features, self.shape) {
                return Err(Problem::Shape);
            }
            Ok(new)
        })?;
        (self.features, self.shape, self.ring) = (features, shape, Some(ring));
        Ok(())
    }

    /// Resets the device, and uses it no more until it is started again.
    pub fn stop(&mut self) {
        self.ring = None;
        self.flights = [None; AT_ONCE];
        let _ = reset(&mut self.bus);
    }

    /// The device's registers and memory.
    pub const fn bus(&mut self) -> &mut B {
        &mut self.bus
    }

    /// How many blocks there are.
    #[must_use]
    pub const fn blocks(&self) -> u64 {
        self.shape.blocks()
    }

    /// The bytes of a block.
    #[must_use]
    pub const fn block_size(&self) -> u32 {
        self.shape.block_size()
    }

    /// Whether the disk can only be read.
    #[must_use]
    pub const fn read_only(&self) -> bool {
        self.features.read_only()
    }

    /// Whether what was written can be lost until [`Work::Flush`].
    #[must_use]
    pub const fn flushes(&self) -> bool {
        self.features.flushes()
    }

    /// Whether so many bytes from a block on can be read or written.
    ///
    /// # Errors
    ///
    /// They cannot.
    pub fn check(&self, first: u64, length: u64) -> Result<(), Refusal> {
        self.shape.check(first, length)
    }

    /// Does some work from a block on, whether or not that is on the disk. `wait` waits a moment for the
    /// device, and says whether to go on.
    ///
    /// # Errors
    ///
    /// The disk has failed, or was not done in time. Then it is reset, so that it uses none of the area's
    /// memory for what comes later.
    pub fn carry_out(
        &mut self,
        first: u64,
        mut work: Work<'_>,
        mut wait: impl FnMut() -> bool,
    ) -> Result<(), Broken> {
        let length = match &work {
            Work::Read(to) => to.len(),
            Work::Write(from) => from.len(),
            Work::Flush => 0,
        };
        self.check(first, length as u64).map_err(|_| Broken)?;
        let mut transfer = Transfer::new(first);
        loop {
            match self.advance(&mut transfer, &mut work) {
                Progress::Done => return Ok(()),
                Progress::Failed => return Err(Broken),
                Progress::Waiting => {}
            }
            if !wait() {
                self.stop();
                return Err(Broken);
            }
        }
    }

    /// Goes on with some work, which is the same each time and the only one until it is done.
    /// The work has to wait if every request that fits is with the device.
    pub fn advance(&mut self, transfer: &mut Transfer, work: &mut Work<'_>) -> Progress {
        let going = self.collect(transfer, work).and_then(|()| {
            if transfer.bad {
                Some(())
            } else {
                self.ask(transfer, work)
            }
        });
        if going.is_none() {
            self.stop();
            return Progress::Failed;
        }
        if self.flights.iter().any(Option::is_some) {
            Progress::Waiting
        } else if transfer.bad {
            Progress::Failed
        } else {
            Progress::Done
        }
    }

    /// Takes what the device has done. `None` if it cannot be believed any more.
    fn collect(&mut self, transfer: &mut Transfer, work: &mut Work<'_>) -> Option<()> {
        let ring = self.ring.as_mut()?;
        loop {
            let (ticket, length) = match ring.receive(&mut self.bus) {
                Received::Nothing => return Some(()),
                Received::Broken => return None,
                Received::Done { ticket, length, .. } => (ticket, length),
            };
            let mut places = (0..).zip(&mut self.flights);
            let (i, flight) = places
                .find(|(_, flight)| flight.is_some_and(|f| f.ticket == ticket))
                .and_then(|(i, flight)| Some((i, flight.take()?)))?;
            transfer.completed = transfer.completed.saturating_add(1);
            let mut status = [0];
            self.bus.get(status_at(i), &mut status);
            let [status] = status;
            if !whole(flight.writable.into(), length, status) {
                transfer.bad = true;
            } else if let Work::Read(data) = work {
                let part = part(flight.offset, flight.bytes).and_then(|r| data.get_mut(r));
                self.bus.get(data_at(i), part?);
            }
        }
    }

    /// Asks the device for as much as fits. `None` if that cannot be done.
    fn ask(&mut self, transfer: &mut Transfer, work: &Work<'_>) -> Option<()> {
        let ring = self.ring.as_mut()?;
        let (kind, length) = match work {
            Work::Read(data) => (READ, data.len() as u64),
            Work::Write(data) => (WRITE, data.len() as u64),
            Work::Flush => (FLUSH, 0),
        };
        let out = self.flights.iter().any(Option::is_some);
        let mut asked = false;
        let size = self.bus.size();
        let fits = |i| data_at(i).saturating_add(ROOM) <= size;
        for (i, flight) in (0..).zip(&mut self.flights).take_while(|(i, _)| fits(*i)) {
            if transfer.all || flight.is_some() {
                continue;
            }
            let piece = self.shape.piece(transfer.first, length, transfer.asked);
            let (sector, bytes) = match piece {
                Some(piece) => (piece.sector, u32::try_from(piece.bytes).ok()?),
                None if kind == FLUSH => (0, 0),
                None => {
                    transfer.all = true;
                    break;
                }
            };
            let (header, status) = (header_at(i), status_at(i));
            self.bus.store64(header, kind.into());
            self.bus.store64(header.saturating_add(8), sector);
            // No status that means success may be left from before.
            self.bus.put(status, &[0xff]);
            if let Work::Write(data) = work {
                self.bus
                    .put(data_at(i), data.get(part(transfer.asked, bytes)?)?);
            }
            let (header, data) = ((header, HEADER), (data_at(i), bytes));
            let (status, writable) = ((status, 1), if kind == READ { bytes } else { 0 });
            let writable = writable.saturating_add(1);
            let made = if kind == FLUSH {
                ring.send(&mut self.bus, [header, status], writable)
            } else {
                ring.send(&mut self.bus, [header, data, status], writable)
            };
            let made = match made {
                Ok(made) => made,
                // A small queue has room for fewer. Then there is one to wait for.
                Err(lean_boot_queue::Refusal::Full) if out || asked => break,
                Err(_) => return None,
            };
            *flight = Some(Flight {
                ticket: made.ticket,
                offset: transfer.asked,
                bytes,
                writable,
            });
            asked = true;
            transfer.asked = transfer.asked.saturating_add(bytes.into());
            transfer.all = kind == FLUSH;
        }
        if asked {
            ring.notify(&mut self.bus);
        }
        Some(())
    }
}

/// Where the header of a request is in the area.
const fn header_at(i: u32) -> u32 {
    SPARE.saturating_add(i.saturating_mul(EACH))
}

/// Where its status is.
const fn status_at(i: u32) -> u32 {
    header_at(i).saturating_add(HEADER)
}

/// Where its data is.
const fn data_at(i: u32) -> u32 {
    PAGE.saturating_add(i.saturating_mul(ROOM))
}

/// Where the data of a request is in that of its transfer.
fn part(offset: u64, bytes: u32) -> Option<core::ops::Range<usize>> {
    let start = usize::try_from(offset).ok()?;
    Some(start..start.checked_add(usize::try_from(bytes).ok()?)?)
}

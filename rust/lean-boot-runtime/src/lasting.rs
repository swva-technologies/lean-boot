// SPDX-License-Identifier: MIT
//! Variables that last: reading them from a disk of their own at the start, and saving them there.
//!
//! What a disk holds, which of its two copies counts and where the next one goes is for the proved
//! core behind [`lean_boot_saved`] to say. Here the disk is read and written, in an order that a
//! power cut at any place leaves with the old variables or the new ones.
//!
//! The firmware does this while boot services run, and the runtime part afterwards.

use lean_boot_saved::{BEFORE, Kind, Place, bytes_mut};
use lean_boot_uefi::Status;
use lean_boot_variables::{Bytes, Store, WORDS};
use lean_boot_virtio::Bus;
pub use lean_boot_virtio::disk::Broken;
use lean_boot_virtio::disk::{Disk, Work};

/// The bytes at the start of a disk that are used.
pub const SIZE: u64 = 1 << 20;
/// The bytes that are read and written at once, or a multiple of them.
const BLOCK: usize = 4096;
/// Where the two copies are.
const PLACES: [u64; 2] = [0x1_0000, 0x9_0000];
/// The bytes that are read at once to see whether a disk is a new one.
const PART: usize = 16 * BLOCK;
/// The most bytes of a copy, in whole blocks.
const COPY: usize = 17 * BLOCK;
const _: () = assert!(lean_boot_saved::most(WORDS) * 8 <= COPY);

/// A disk, by bytes. Places and lengths are multiples of 4,096 below [`SIZE`].
pub trait Medium {
    /// Fills some bytes with what the disk holds.
    ///
    /// # Errors
    ///
    /// The disk has failed.
    fn read(&mut self, at: u64, to: &mut [u8]) -> Result<(), Broken>;
    /// Writes some bytes.
    ///
    /// # Errors
    ///
    /// The disk has failed. It may hold any part of them.
    fn write(&mut self, at: u64, from: &[u8]) -> Result<(), Broken>;
    /// Makes everything that was written last.
    ///
    /// # Errors
    ///
    /// The disk has failed.
    fn flush(&mut self) -> Result<(), Broken>;
}

/// A virtio disk. The second part waits a moment for it, and says whether there is time left.
#[allow(missing_debug_implementations)]
pub struct Timed<'d, B, W>(pub &'d mut Disk<B>, pub W);

impl<B: Bus, W: FnMut() -> bool> Timed<'_, B, W> {
    /// Does something from a byte on.
    fn carry_out(&mut self, at: u64, work: Work<'_>) -> Result<(), Broken> {
        let first = at.checked_div(self.0.block_size().into());
        self.0.carry_out(first.ok_or(Broken)?, work, &mut self.1)
    }
}

impl<B: Bus, W: FnMut() -> bool> Medium for Timed<'_, B, W> {
    fn read(&mut self, at: u64, to: &mut [u8]) -> Result<(), Broken> {
        self.carry_out(at, Work::Read(to))
    }

    fn write(&mut self, at: u64, from: &[u8]) -> Result<(), Broken> {
        self.carry_out(at, Work::Write(from))
    }

    fn flush(&mut self) -> Result<(), Broken> {
        self.carry_out(0, Work::Flush)
    }
}

/// Whether a disk can keep variables: it can be written and flushed, and has [`SIZE`] bytes.
///
/// # Errors
///
/// What it lacks.
pub fn fits<B: Bus>(disk: &Disk<B>) -> Result<(), &'static str> {
    let bytes = disk.blocks().saturating_mul(disk.block_size().into());
    if disk.read_only() || !disk.flushes() {
        Err("it cannot be written, or not flushed")
    } else if bytes < SIZE {
        Err("it is too small")
    } else {
        Ok(())
    }
}

/// Why a disk is not used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unused {
    /// It holds something else.
    Foreign,
    /// It cannot be read.
    Broken,
}

impl From<Broken> for Unused {
    fn from(_: Broken) -> Self {
        Self::Broken
    }
}

/// What the firmware knows of the disk with the variables. If all its bytes are 0, it knows nothing.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Saved {
    /// Whether it has its mark.
    marked: bool,
    /// Where the next copy goes.
    place: Place,
    /// Whether variables last that only programs before the operating system can read.
    all: bool,
    /// The first two words of each place, as they were read or written last: a checksum and a number.
    seen: [[u64; 2]; 2],
}

impl AsRef<Self> for Saved {
    fn as_ref(&self) -> &Self {
        self
    }
}

impl Saved {
    /// Reads the variables of a disk into a store, whatever that held. Nothing is written. The buffer
    /// may hold anything.
    ///
    /// # Errors
    ///
    /// The disk is not used, and the store holds nothing.
    pub fn load<const W: usize>(
        disk: &mut impl Medium,
        buffer: &mut [u64; W],
        store: &mut Store<W>,
        all: bool,
    ) -> Result<Self, Unused> {
        store.start();
        let marked = is_marked(disk, bytes_mut(buffer))?;
        let seen = if marked {
            look(disk, buffer)?
        } else {
            [[0; 2]; 2]
        };
        let numbers = seen.map(|[_, number]| number);
        let read = |second: bool, words: &mut [u64]| {
            if !marked {
                // Zeros are no copy.
                return Ok(());
            }
            disk.read(place(second), start(bytes_mut(words), COPY)?)
        };
        let place = lean_boot_saved::load(numbers, read, buffer, store, all)?;
        Ok(Self {
            marked,
            place,
            all,
            seen,
        })
    }

    /// Whether the disk is as it was after the last call: nobody else has saved anything on it since, and it
    /// is no other disk. The buffer may hold anything.
    ///
    /// # Errors
    ///
    /// The disk has failed.
    pub fn is_as_before<const W: usize>(
        &self,
        disk: &mut impl Medium,
        buffer: &mut [u64; W],
    ) -> Result<bool, Broken> {
        let first = start(bytes_mut(buffer), BLOCK)?;
        disk.read(0, first)?;
        let kind = if self.marked { Kind::Ours } else { Kind::Blank };
        Ok(lean_boot_saved::kind(first) == kind && look(disk, buffer)? == self.seen)
    }

    /// Whether two stores have the same lasting variables, in the same order.
    #[must_use]
    pub fn same<const W: usize>(&self, one: &mut Store<W>, other: &mut Store<W>) -> bool {
        let mut places = [0; 2];
        // A variable takes a word or more, so this ends.
        for _ in 0..=W {
            let [a, b] = places;
            let one = lean_boot_saved::next(one, self.all, a);
            let other = lean_boot_saved::next(other, self.all, b);
            let (Some((one, a)), Some((other, b))) = (one, other) else {
                return one.is_none() && other.is_none();
            };
            let same = one.vendor() == other.vendor()
                && one.attributes() == other.attributes()
                && one.name().as_slice() == other.name().as_slice()
                && one.data().as_slice() == other.data().as_slice();
            if !same {
                return false;
            }
            places = [a, b];
        }
        false
    }

    /// Saves the lasting variables of a store. The buffer may hold anything.
    ///
    /// # Errors
    ///
    /// The disk has failed. It holds the variables of the last time, or these. The next copy goes to
    /// the same place, so that those of the last time stay.
    pub fn save<const W: usize>(
        &mut self,
        disk: &mut impl Medium,
        store: &mut Store<W>,
        buffer: &mut [u64; W],
    ) -> Result<(), Broken> {
        if !self.marked {
            // Without it a cut in the first copy would make the disk look like somebody else's.
            buffer.fill(0);
            let first = start(bytes_mut(buffer), BLOCK)?;
            for (to, byte) in first.iter_mut().zip(lean_boot_saved::MARK) {
                *to = byte;
            }
            disk.write(0, first)?;
            disk.flush()?;
            self.marked = true;
        }
        // What comes after the copy in its last block are zeros.
        buffer.fill(0);
        let (copy, after) = lean_boot_saved::save(self.place, store, buffer, self.all);
        let length = size_of_val(copy).div_ceil(BLOCK).saturating_mul(BLOCK);
        let words = buffer.get(BEFORE..).unwrap_or_default();
        if length > size_of_val(words) {
            return Err(Broken);
        }
        disk.write(
            place(self.place.second),
            Bytes::of(words, length).as_slice(),
        )?;
        disk.flush()?;
        let [first, second] = &mut self.seen;
        let seen = if self.place.second { second } else { first };
        for (to, word) in seen.iter_mut().zip(words) {
            *to = *word;
        }
        self.place = after;
        Ok(())
    }
}

/// Memory for the work with the disk. A guest without one has none.
#[derive(Debug)]
#[repr(C)]
pub struct Room {
    /// For a copy of the variables as it is on the disk.
    pub copy: [u64; WORDS],
    /// For the store as it was before a change.
    before: [u64; WORDS],
}

/// Changes the variables with `work`, and calls `save` if a lasting one is another now, with the memory for
/// its work.
///
/// # Errors
///
/// Those of the change, or the disk has failed. Then the variables are as before, though the disk may have the
/// new ones if it was done too late.
pub fn change<D: AsRef<Saved>>(
    store: &mut Store<WORDS>,
    room: &mut Room,
    disk: &mut D,
    work: impl FnOnce(&mut Store<WORDS>) -> Result<(), Status>,
    save: impl FnOnce(&mut D, &mut Store<WORDS>, &mut [u64; WORDS]) -> Result<(), Broken>,
) -> Result<(), Status> {
    let Room { copy, before } = room;
    before.copy_from_slice(store.words());
    work(store)?;
    if disk.as_ref().same(Store::within(before), store) {
        return Ok(());
    }
    save(disk, store, copy).map_err(|Broken| {
        store.words().copy_from_slice(before);
        Status::DEVICE_ERROR
    })
}

/// Reads the first two words of each place.
fn look<const W: usize>(
    disk: &mut impl Medium,
    buffer: &mut [u64; W],
) -> Result<[[u64; 2]; 2], Broken> {
    let mut seen = [[0; 2]; 2];
    for (words, at) in seen.iter_mut().zip(PLACES) {
        disk.read(at, start(bytes_mut(buffer), BLOCK)?)?;
        *words = buffer.first_chunk().copied().unwrap_or_default();
    }
    Ok(seen)
}

/// Where a copy is.
const fn place(second: bool) -> u64 {
    let [first, other] = PLACES;
    if second { other } else { first }
}

/// So many bytes at the start of a buffer.
fn start(buffer: &mut [u8], length: usize) -> Result<&mut [u8], Broken> {
    buffer.get_mut(..length).ok_or(Broken)
}

/// Whether a disk has the mark. One that has not is new if there are zeros only.
fn is_marked(disk: &mut impl Medium, buffer: &mut [u8]) -> Result<bool, Unused> {
    let first = start(buffer, BLOCK)?;
    disk.read(0, first)?;
    match lean_boot_saved::kind(first) {
        Kind::Ours => return Ok(true),
        Kind::Foreign => return Err(Unused::Foreign),
        Kind::Blank => {}
    }
    let part = start(buffer, PART)?;
    for at in (0..SIZE).step_by(PART) {
        disk.read(at, part)?;
        if lean_boot_saved::kind(part) != Kind::Blank {
            return Err(Unused::Foreign);
        }
    }
    Ok(false)
}

#[cfg(test)]
#[allow(clippy::pedantic, clippy::restriction)]
mod tests;

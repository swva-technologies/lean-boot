// SPDX-License-Identifier: MIT
//! What virtio devices say of themselves, and what the bytes of a terminal mean.
//!
//! Every decision on such a number is made by Lean code, `LeanBoot.Devices.Impl`, that
//! `build.rs` compiles and links. It is proved to do what `LeanBoot.Devices.Spec` says, and so
//! to keep the promises of `LeanBoot.Devices.Promise`. This crate gives the numbers types.

#![no_std]
#![allow(unsafe_code)]

pub mod calls;

/// A kind of device that the firmware uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A disk.
    Disk = 2,
    /// A console.
    Console = 3,
    /// A source of entropy.
    Entropy = 4,
}

/// The kind of device behind some registers, by what they hold: the device's number, the magic
/// value and the version.
#[must_use]
pub fn kind(id: u32, magic: u32, version: u32) -> Option<Kind> {
    match calls::kind(id.into(), magic.into(), version.into()) {
        2 => Some(Kind::Disk),
        3 => Some(Kind::Console),
        4 => Some(Kind::Entropy),
        _ => None,
    }
}

/// The features that the firmware takes of a device.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Features(u64);

impl Features {
    /// Those to take of a device that offers these. `None` if it does not follow Virtio 1.
    #[must_use]
    pub fn of(kind: Kind, offered: u64) -> Option<Self> {
        let taken = calls::features(kind as u64, offered);
        (taken != 0).then_some(Self(taken))
    }

    /// The low half and the high half, as the registers take them.
    #[must_use]
    #[allow(clippy::cast_possible_truncation)]
    pub const fn halves(self) -> [u32; 2] {
        [self.0 as u32, (self.0 >> 32) as u32]
    }

    /// Whether the disk can only be read: `VIRTIO_BLK_F_RO`.
    #[must_use]
    pub const fn read_only(self) -> bool {
        self.0 >> 5 & 1 == 1
    }

    /// Whether the disk has a cache to write back: `VIRTIO_BLK_F_FLUSH`.
    #[must_use]
    pub const fn flushes(self) -> bool {
        self.0 >> 9 & 1 == 1
    }
}

/// Why a transfer is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It is not of whole blocks.
    Size,
    /// Not all of it is on the disk.
    Outside,
}

/// The shape of a disk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Disk {
    blocks: u64,
    size: u32,
    largest: u64,
}

/// Part of a transfer that one request can do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Piece {
    /// The first sector, of 512 bytes whatever the blocks are.
    pub sector: u64,
    /// How many bytes.
    pub bytes: u64,
}

impl Disk {
    /// A disk that states these numbers in its configuration: how many sectors it has, the most
    /// bytes of a buffer, and the size of a block. A request has room for `room` bytes. `None`
    /// if the disk cannot be used.
    #[must_use]
    pub fn of(features: Features, sectors: u64, most: u32, block: u32, room: u64) -> Option<Self> {
        let size = calls::block_size(features.0, block.into());
        let blocks = calls::blocks(size, sectors);
        let largest = calls::largest(size, features.0, room, most.into());
        (size != 0 && blocks != 0 && largest != 0).then_some(Self {
            blocks,
            size: u32::try_from(size).ok()?,
            largest,
        })
    }

    /// How many blocks there are. At least one.
    #[must_use]
    pub const fn blocks(&self) -> u64 {
        self.blocks
    }

    /// The bytes of a block: 512 or 4,096.
    #[must_use]
    pub const fn block_size(&self) -> u32 {
        self.size
    }

    /// Whether `length` bytes from block `first` on can be read or written.
    ///
    /// # Errors
    ///
    /// They cannot.
    pub fn check(&self, first: u64, length: u64) -> Result<(), Refusal> {
        check(self.blocks, self.size, first, length)
    }

    /// The next part of a transfer that passed [`Self::check`], after `done` bytes.
    #[must_use]
    pub fn piece(&self, first: u64, length: u64, done: u64) -> Option<Piece> {
        let left = length.checked_sub(done).filter(|&left| left != 0)?;
        Some(Piece {
            sector: calls::sector(self.size.into(), first, done),
            bytes: calls::piece(self.largest, left),
        })
    }
}

/// Whether `length` bytes from block `first` on can be read or written, where there are so many
/// blocks of `size` bytes: those of a disk, or of a part of one.
///
/// # Errors
///
/// They cannot.
pub fn check(blocks: u64, size: u32, first: u64, length: u64) -> Result<(), Refusal> {
    match calls::refusal(blocks, size.into(), first, length) {
        0 => Ok(()),
        1 => Err(Refusal::Size),
        _ => Err(Refusal::Outside),
    }
}

/// Whether a completed request did all it was asked for.
#[must_use]
pub fn whole(writable: u64, length: u32, status: u8) -> bool {
    calls::whole(writable, length.into(), status.into()) == 1
}

/// A key that somebody pressed: an `EFI_INPUT_KEY`. One of the two is 0.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Key {
    /// What key without a character it is.
    pub scan: u16,
    /// The character.
    pub char: u16,
}

/// What a terminal has sent of a key so far.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Keys(u64);

impl Keys {
    /// Takes one byte, and gives the key that is complete with it.
    pub fn take(&mut self, byte: u8) -> Option<Key> {
        self.next(calls::key(self.0, byte.into()))
    }

    /// Whether a key has begun and is not complete.
    #[must_use]
    pub const fn waits(&self) -> bool {
        self.0 != 0
    }

    /// Takes it that no more bytes come for now, and gives the key that this means.
    pub fn quiet(&mut self) -> Option<Key> {
        self.next(calls::quiet(self.0))
    }

    /// Splits an answer of the core into the state and the key.
    #[allow(clippy::cast_possible_truncation)]
    fn next(&mut self, word: u64) -> Option<Key> {
        self.0 = word & 0xffff;
        let key = Key {
            scan: (word >> 32) as u16,
            char: (word >> 16) as u16,
        };
        (key != Key::default()).then_some(key)
    }
}

/// Whether all of a range is inside another. Both are given by their first address and their
/// length.
#[must_use]
pub fn holds(outer: (u64, u64), inner: (u64, u64)) -> bool {
    calls::inside(inner.0, inner.1, outer.0, outer.1) == 1
}

/// Whether a pool, given by its first address and its length, is one for the disk with the
/// variables: whole frames of 64 KiB, and two of them at least.
#[must_use]
pub fn framed((start, length): (u64, u64)) -> bool {
    calls::framed(start, length) == 1
}

/// Finds a place of whole pages for `size` bytes in a pool, that touches none of the ranges
/// in `taken`. All are given by their first address and their length.
#[must_use]
pub fn place(
    pool: (u64, u64),
    size: u64,
    taken: impl Iterator<Item = (u64, u64)> + Clone,
) -> Option<u64> {
    let mut at = calls::page_from(pool.0);
    // Each round but the last goes past one of the ranges, for good.
    for _ in 0..=taken.clone().count() {
        if at == 0 || calls::inside(at, size, pool.0, pool.1) != 1 {
            return None;
        }
        let blocked = |&(start, length): &(u64, u64)| calls::beside(at, size, start, length) != at;
        match taken.clone().find(blocked) {
            None => return Some(at),
            Some((start, length)) => at = calls::beside(at, size, start, length),
        }
    }
    None
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    #[test]
    fn a_place_goes_past_all_that_is_taken() {
        let pool = (0x1_0800, 0x8000);
        let find = |size, taken: &[(u64, u64)]| place(pool, size, taken.iter().copied());
        assert_eq!(find(0x1000, &[]), Some(0x1_1000));
        assert_eq!(
            find(0x1000, &[(0x1_2fff, 1), (0x1_1000, 0x1800)]),
            Some(0x1_3000)
        );
        assert_eq!(find(0x7800, &[]), Some(0x1_1000));
        assert_eq!(find(0x7801, &[]), None);
        assert_eq!(find(0x1000, &[(0, u64::MAX)]), None);
        assert_eq!(place((u64::MAX - 5, 5), 1, [].into_iter()), None);
    }

    #[test]
    fn a_transfer_is_cut_in_pieces() {
        let features = Features::of(Kind::Disk, u64::MAX).unwrap();
        let disk = Disk::of(features, 100, 9000, 4096, 1 << 16).unwrap();
        assert_eq!((disk.blocks(), disk.block_size()), (12, 4096));
        assert_eq!(disk.check(8, 4 * 4096), Ok(()));
        assert_eq!(disk.check(9, 4 * 4096), Err(Refusal::Outside));
        assert_eq!(disk.check(0, 4095), Err(Refusal::Size));
        let piece = |done| disk.piece(9, 3 * 4096, done).map(|p| (p.sector, p.bytes));
        assert_eq!(piece(0), Some((72, 8192)));
        assert_eq!(piece(8192), Some((88, 4096)));
        assert_eq!(piece(3 * 4096), None);
        assert_eq!(Disk::of(features, 100, 9000, 1024, 1 << 16), None);
        assert_eq!(Disk::of(features, 100, 100, 512, 1 << 16), None);
    }

    #[test]
    fn keys_are_read() {
        let mut keys = Keys::default();
        let mut typed = [Key::default(); 8];
        let mut places = typed.iter_mut();
        for &byte in b"a\x1b[1;5C\x1bOP\x1b[24~\x7f\x1b\x1b" {
            if let Some(key) = keys.take(byte) {
                *places.next().unwrap() = key;
            }
        }
        assert!(keys.waits());
        *places.next().unwrap() = keys.quiet().unwrap();
        assert!(!keys.waits() && keys.quiet().is_none());
        let codes = typed.map(|key| (key.scan, key.char));
        let esc = (0x17, 0);
        assert_eq!(
            codes,
            [(0, 97), (3, 0), (11, 0), (22, 0), (0, 8), esc, esc, (0, 0)]
        );
    }
}

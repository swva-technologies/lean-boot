// SPDX-License-Identifier: MIT
//! Replays the vectors that `AuthenticodeVectors.lean`, `ListVectors.lean` and `SignedListVectors.lean` print: files,
//! lists of hashes and signed ones, and the specifications' answers.

use lean_boot_authenticode::Places;

use crate::replay::{Failure, Numbers};

/// The files, as decimal numbers with white space between them.
const FILES: &str = include_str!(concat!(env!("OUT_DIR"), "/files.vectors"));
/// The lists, in the same form.
const LISTS: &str = include_str!(concat!(env!("OUT_DIR"), "/lists.vectors"));
/// The files with signed lists, in the same form.
const SIGNED: &str = include_str!(concat!(env!("OUT_DIR"), "/signed_lists.vectors"));
/// The number that ends the vectors.
const END: usize = 999;
/// The most bytes of a file or a list.
const BYTES: usize = 600;
/// The most bytes of a file with a signed list.
const SIGNED_BYTES: usize = 17_000;

/// What divides a file, to replay.
pub(crate) type Divide = fn(&[u8]) -> Option<Places>;
/// What looks for a hash in a list, to replay.
pub(crate) type Allows = fn(&[u8], &[u8; 32]) -> bool;
/// What looks at what surrounds a signed list, to replay.
pub(crate) type Fits = fn(&[u8], u64) -> bool;

/// Reads the next file or list, or says that there is none.
fn read<'a, const N: usize>(
    vectors: &mut Numbers,
    memory: &'a mut [u8; N],
) -> Result<Option<&'a [u8]>, Failure> {
    let size = vectors.next()?;
    if size == END {
        return if vectors.any_left() {
            Err(Failure::Malformed)
        } else {
            Ok(None)
        };
    }
    for (byte, i) in memory.iter_mut().zip((0..=u8::MAX).cycle()) {
        *byte = i.wrapping_mul(37).wrapping_add(11);
    }
    for _ in 0..vectors.next::<usize>()? {
        let at: usize = vectors.next()?;
        let number: u32 = vectors.next()?;
        // A place past the end is in no file.
        for (byte, part) in memory.iter_mut().skip(at).zip(number.to_le_bytes()) {
            *byte = part;
        }
    }
    memory.get(..size).map(Some).ok_or(Failure::Malformed)
}

/// Compares the places with the specification's. Returns how many answers agreed.
pub(crate) fn replay_files(divide: Divide) -> Result<usize, Failure> {
    let mut vectors = Numbers::of(FILES);
    let mut memory = [0; BYTES];
    let mut agreed: usize = 0;
    while let Some(file) = read(&mut vectors, &mut memory)? {
        let expected = match vectors.next()? {
            0_u8 => None,
            1 => Some(Places {
                checksum: vectors.next()?,
                entry: vectors.next()?,
                rest: vectors.next()?,
                stop: vectors.next()?,
            }),
            _ => return Err(Failure::Malformed),
        };
        if divide(file) != expected {
            return Err(Failure::Differs(agreed));
        }
        agreed = agreed.saturating_add(1);
    }
    Ok(agreed)
}

/// Compares what is found in lists with the specification. Returns how many answers agreed.
pub(crate) fn replay_lists(allows: Allows) -> Result<usize, Failure> {
    let mut vectors = Numbers::of(LISTS);
    let mut memory = [0; BYTES];
    let mut agreed: usize = 0;
    while let Some(list) = read(&mut vectors, &mut memory)? {
        let mut hash = [0; 32];
        for byte in &mut hash {
            *byte = vectors.next()?;
        }
        let expected = match vectors.next()? {
            0_u8 => false,
            1 => true,
            _ => return Err(Failure::Malformed),
        };
        if allows(list, &hash) != expected {
            return Err(Failure::Differs(agreed));
        }
        agreed = agreed.saturating_add(1);
    }
    Ok(agreed)
}

/// Compares what is said of files with signed lists with the specification. Returns how many answers agreed.
#[inline(never)]
pub(crate) fn replay_signed(fits: Fits) -> Result<usize, Failure> {
    let mut vectors = Numbers::of(SIGNED);
    let mut memory = [0; SIGNED_BYTES];
    let mut agreed: usize = 0;
    while let Some(file) = read(&mut vectors, &mut memory)? {
        let lowest = vectors.next()?;
        let expected = match vectors.next()? {
            0_u8 => false,
            1 => true,
            _ => return Err(Failure::Malformed),
        };
        if fits(file, lowest) != expected {
            return Err(Failure::Differs(agreed));
        }
        agreed = agreed.saturating_add(1);
    }
    Ok(agreed)
}

/// The bytes of a list of 100 hashes.
#[cfg(target_os = "none")]
pub(crate) const LONG: usize = 28 + 48 * 100;

/// Writes numbers at places.
#[cfg(target_os = "none")]
fn write(bytes: &mut [u8], numbers: &[(usize, u32)]) {
    for (at, number) in numbers {
        for (byte, part) in bytes.iter_mut().skip(*at).zip(number.to_le_bytes()) {
            *byte = part;
        }
    }
}

/// Makes a list of 100 hashes that differ.
#[cfg(target_os = "none")]
pub(crate) fn fill(list: &mut [u8; LONG]) {
    for (hash, i) in list.iter_mut().skip(28 + 16).step_by(48).zip(1..) {
        *hash = i;
    }
    let header = [
        (0, 0xc1c4_1626),
        (4, 0x4092_504c),
        (8, 0xf941_a9ac),
        (12, 0x2843_9336),
        (16, 28 + 48 * 100),
        (24, 48),
    ];
    write(list, &header);
}

/// The header of a program, and signatures of 8 bytes.
#[cfg(target_os = "none")]
pub(crate) fn signed() -> [u8; 512] {
    let mut file = [0; 512];
    let numbers = [
        (0x3c, 64),
        (64 + 24, 0x20b),
        (64 + 132, 16),
        (64 + 168, 504),
        (64 + 172, 8),
    ];
    write(&mut file, &numbers);
    file
}

/// What surrounds an empty signed list with the number 0.
#[cfg(target_os = "none")]
pub(crate) fn framed() -> [u8; 7908] {
    let mut file = [0; 7908];
    let mark = [
        (7856, 0x656c_0000),
        (7860, 0x622d_6e61),
        (7864, 0x2074_6f6f),
        (7868, 0x7473_696c),
    ];
    write(&mut file, &mark);
    file
}

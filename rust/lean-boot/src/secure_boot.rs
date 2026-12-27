// SPDX-License-Identifier: MIT
//! Secure Boot: only programs whose hash is on a list may start.
//!
//! The list is in a page of the image, which whoever makes the image fills in. Without one, every
//! program may start. Which bytes are hashed, and whether the list has the hash, is for the proved cores to
//! say. Here they are asked in the right order, about a copy of the file that nothing else can change.

use core::fmt::Write;
use core::ops::Range;

use lean_boot_uefi::Status;

use crate::pointers::Reach;
use crate::registers::Console;
use crate::start;
use crate::state::State;

/// The size of the page.
pub(crate) const PAGE_BYTES: usize = 4096;
/// Where the list begins in it, after the mark, the size of the list and 8 bytes of zeros.
const LIST: u64 = 32;

/// The list, if there is to be one. A size that the page has no room for stands for a list without hashes,
/// so that a page that is damaged allows nothing.
pub(crate) fn list(reach: &Reach) -> Option<&[u8]> {
    let page = start::allowed();
    let size: u64 = reach.load(page.saturating_add(16)).unwrap_or(u64::MAX);
    if size == 0 {
        return None;
    }
    let fits = size <= (PAGE_BYTES as u64).saturating_sub(LIST);
    let list = fits.then(|| reach.bytes(page.saturating_add(LIST), size).ok());
    Some(list.flatten().unwrap_or_default())
}

/// Refuses a program that the list does not have. The file is in memory of the firmware's own. Gives the
/// part of it that is to be loaded, in which every byte that the hash leaves out is now a zero.
pub(crate) fn check(s: &mut State, file: Range<u64>) -> Result<Range<u64>, Status> {
    let Some(list) = list(&s.reach) else {
        return Ok(file);
    };
    let size = file.end.saturating_sub(file.start);
    let bytes = s.reach.bytes(file.start, size)?;
    let places = lean_boot_authenticode::places(bytes);
    let pieces = places.and_then(|p| {
        let second = p.checksum.checked_add(4)?..p.entry;
        let pieces = [
            bytes.get(..p.checksum)?,
            bytes.get(second)?,
            bytes.get(p.rest..p.stop)?,
        ];
        Some((p, pieces))
    });
    let Some((places, pieces)) = pieces else {
        let _ = writeln!(Console, "refused: this is no program that can be hashed");
        return Err(Status::ACCESS_DENIED);
    };
    let hash = lean_boot_sha256::of_all(&pieces);
    if !lean_boot_hash_list::allows(list, &hash) {
        let _ = write!(Console, "refused: the list does not have the program ");
        for byte in hash {
            let _ = write!(Console, "{byte:02x}");
        }
        let _ = writeln!(Console);
        return Err(Status::ACCESS_DENIED);
    }
    let bytes = s.reach.bytes_mut(file.start, size)?;
    for unhashed in [
        places.checksum..places.checksum.saturating_add(4),
        places.entry..places.rest,
    ] {
        let unhashed = bytes.get_mut(unhashed).ok_or(Status::LOAD_ERROR)?;
        unhashed.fill(0);
    }
    Ok(file.start..file.start.saturating_add(places.stop as u64))
}

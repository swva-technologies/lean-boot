// SPDX-License-Identifier: MIT
//! Secure Boot: only programs whose hash is on a list may start.
//!
//! One list is in a page of the image, which whoever makes the image fills in. Without it, every program may
//! start. The page can also have a public key. Then a file on a disk can hold a second list, with a signature by
//! that key. Which bytes are hashed, whether a list has the hash, and whether the file counts is for the proved
//! cores to say. Here they are asked in the right order, about copies that nothing else can change.

use core::fmt::Write;
use core::ops::Range;

use lean_boot::volumes::Path;
use lean_boot_memory::Kind;
use lean_boot_signed_list::{LIST, MOST, fits};
use lean_boot_uefi::Status;

use crate::pointers::Reach;
use crate::registers::Console;
use crate::state::State;
use crate::{files, runtime, start};

/// The size of the page.
pub(crate) const PAGE_BYTES: usize = 4096;
/// Where the list begins in it. Before it are the mark of 16 bytes, the size of the list, the lowest number that
/// a signed list may have, and the public key.
const FIRST: u64 = 64;

/// The file with the signed list, from the root of a file system.
const NAME: &str = r"\EFI\LEANBOOT\ALLOWED.DB";

/// The list in the image, if there is to be one. A size that the page has no room for stands for a list without
/// hashes, so that a page that is damaged allows nothing.
pub(crate) fn list(reach: &Reach) -> Option<&[u8]> {
    let page = start::allowed();
    let size: u64 = reach.load(page.saturating_add(16)).unwrap_or(u64::MAX);
    if size == 0 {
        return None;
    }
    let fits = size <= (PAGE_BYTES as u64).saturating_sub(FIRST);
    let list = fits.then(|| reach.bytes(page.saturating_add(FIRST), size).ok());
    Some(list.flatten().unwrap_or_default())
}

/// The public key in the image, and the lowest number of a signed list. Zeros stand for no key.
fn key(reach: &Reach) -> Option<([u8; 32], u64)> {
    let page = start::allowed();
    let lowest = reach.load(page.saturating_add(24)).ok()?;
    let key = reach.bytes(page.saturating_add(32), 32).ok()?;
    let key = *key.first_chunk()?;
    (key != [0; 32]).then_some((key, lowest))
}

/// Looks for the file with the signed list, once, on the first file system that has it. If the file counts, its
/// programs may start too. No program can name the memory that the file is read into.
pub(crate) fn find(s: &mut State, room: &'static mut [u8; MOST]) -> Result<(), Status> {
    if list(&s.reach).is_none() {
        return Ok(());
    }
    let Some((key, lowest)) = key(&s.reach) else {
        return Ok(());
    };
    let mut name = [0; NAME.len()];
    for (to, byte) in name.iter_mut().zip(NAME.bytes()) {
        *to = byte.into();
    }
    let path = Path::ROOT.go(&name).map_err(|_| Status::NOT_FOUND)?;
    let Some((system, file)) = files::first(s, &path) else {
        let _ = writeln!(Console, "no signed list: no disk has {NAME}");
        return Ok(());
    };
    let refused = |why| {
        let _ = writeln!(Console, "the signed list is refused: {why}");
        Ok(())
    };
    let size = usize::try_from(file.1).unwrap_or(usize::MAX);
    let Some(bytes) = room.get_mut(..size) else {
        return refused("it is too large");
    };
    if files::read_into(s, system, file, bytes).is_err() {
        return refused("it cannot be read");
    }
    let bytes: &'static [u8] = bytes;
    if !fits(bytes, lowest) {
        return refused("its form is not right, or its number is too low");
    }
    if lean_boot_signature::signed(&key, bytes).is_none() {
        return refused("its signature is not right");
    }
    s.signed = bytes.get(LIST..).unwrap_or_default();
    let _ = writeln!(Console, "the signed list is good");
    Ok(())
}

/// Puts both lists into the variable `db`, one after the other, as UEFI has it. Lists without bytes
/// leave nothing to set.
pub(crate) fn show(s: &mut State) -> Result<(), Status> {
    let first = list(&s.reach).unwrap_or_default().len() as u64;
    let second = s.signed.len() as u64;
    if first.saturating_add(second) == 0 {
        return Ok(());
    }
    let both = s
        .memory
        .allocate_pool(Kind::BOOT_DATA, first.saturating_add(second))?;
    let from = start::allowed().saturating_add(FIRST);
    let written = s.reach.copy(from, both, first).and_then(|()| {
        let rest = s.reach.bytes_mut(both.saturating_add(first), second)?;
        rest.copy_from_slice(s.signed);
        let all = s.reach.bytes(both, first.saturating_add(second))?;
        runtime::allowed(s.own, all)
    });
    let _ = s.memory.free_pool(both);
    written
}

/// Refuses a program that no list has. The file is in memory of the firmware's own. Gives the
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
    let has = |list| lean_boot_hash_list::allows(list, &hash);
    if !has(list) && !has(s.signed) {
        let _ = write!(Console, "refused: no list has the program ");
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

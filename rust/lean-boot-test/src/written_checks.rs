// SPDX-License-Identifier: MIT
//! The checks before a program is loaded, written directly in Rust. They exist only to be compared with the
//! proved ones, in answers and in instructions; nothing else may use them.

use lean_boot_authenticode::Places;

/// The number of 16 bits at a place.
fn half(bytes: &[u8], at: usize) -> Option<u16> {
    let (part, _) = bytes.get(at..)?.split_first_chunk()?;
    Some(u16::from_le_bytes(*part))
}

/// The number of 32 bits at a place.
fn word(bytes: &[u8], at: usize) -> Option<usize> {
    let (part, _) = bytes.get(at..)?.split_first_chunk()?;
    usize::try_from(u32::from_le_bytes(*part)).ok()
}

/// The places that divide a file.
pub(crate) fn places(file: &[u8]) -> Option<Places> {
    let header = word(file, 0x3c)?;
    if half(file, header.checked_add(24)?)? != 0x20b {
        return None;
    }
    let checksum = header.checked_add(88)?;
    let end = file.len();
    if word(file, header.checked_add(132)?)? <= 4 {
        return Some(Places {
            checksum,
            entry: end,
            rest: end,
            stop: end,
        });
    }
    let entry = header.checked_add(168)?;
    let rest = header.checked_add(176)?;
    let start = word(file, entry)?;
    let length = word(file, header.checked_add(172)?)?;
    let stop = if length == 0 {
        end
    } else if rest <= start && start.checked_add(length)? == end {
        start
    } else {
        return None;
    };
    Some(Places {
        checksum,
        entry,
        rest,
        stop,
    })
}

/// The type of a list of SHA-256 hashes, as its bytes lie in memory.
const TYPE: [u8; 16] = [
    0x26, 0x16, 0xc4, 0xc1, 0x4c, 0x50, 0x92, 0x40, 0xac, 0xa9, 0x41, 0xf9, 0x36, 0x93, 0x43, 0x28,
];

/// Whether the list has the hash.
pub(crate) fn allows(list: &[u8], hash: &[u8; 32]) -> bool {
    let Some((header, entries)) = list.split_first_chunk::<28>() else {
        return false;
    };
    let (entries, left) = entries.as_chunks::<48>();
    header.starts_with(&TYPE)
        && word(header, 16) == Some(list.len())
        && word(header, 20) == Some(0)
        && word(header, 24) == Some(48)
        && left.is_empty()
        && entries.iter().any(|entry| entry.ends_with(hash))
}

/// Whether what surrounds a signed list is right, for the lowest number that counts.
pub(crate) fn fits(file: &[u8], lowest: u64) -> bool {
    let after = file.get(7856..).filter(|_| file.len() <= 16_384);
    let number = after
        .and_then(|message| message.strip_prefix(b"\0\0lean-boot list"))
        .and_then(|rest| rest.first_chunk());
    number.is_some_and(|number| lowest <= u64::from_le_bytes(*number))
}

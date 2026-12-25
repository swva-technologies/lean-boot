// SPDX-License-Identifier: MIT
//! New addresses, by the map that an operating system gives `SetVirtualAddressMap` (UEFI 2.11,
//! section 8.4).

use lean_boot_uefi::Address;

/// The bytes of an `EFI_MEMORY_DESCRIPTOR` that are read. An entry of a map can be longer.
pub const DESCRIPTOR: u64 = 40;
/// The bytes of a page.
const PAGE: u64 = 4096;
/// `EFI_MEMORY_RUNTIME`.
const RUNTIME: u64 = 1 << 63;

/// The number at a place in an entry.
fn number(entry: &[u8], at: usize) -> Option<u64> {
    let bytes = entry.get(at..)?.first_chunk()?;
    Some(u64::from_le_bytes(*bytes))
}

/// The new address of a range, if an entry of the map gives one to all of it. Each entry has
/// `each` bytes.
#[must_use]
pub fn convert(map: &[u8], each: usize, start: Address, length: u64) -> Option<Address> {
    // An iterator over parts of the map would divide, and could then stop with a panic.
    let mut rest = map;
    while let Some((entry, others)) = rest.split_at_checked(each.max(1)) {
        rest = others;
        let numbers = (
            number(entry, 8),
            number(entry, 16),
            number(entry, 24),
            number(entry, 32),
        );
        let (Some(old), Some(new), Some(pages), Some(attributes)) = numbers else {
            return None;
        };
        let inside = start.checked_sub(old);
        let size = pages.checked_mul(PAGE);
        if let (Some(inside), Some(size)) = (inside, size)
            && attributes & RUNTIME != 0
            && size.checked_sub(inside).is_some_and(|left| length <= left)
        {
            let to = new.checked_add(inside)?;
            to.checked_add(length)?;
            return Some(to);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use std::vec::Vec;

    fn map(entries: &[[u64; 4]], each: usize) -> Vec<u8> {
        let mut map = Vec::new();
        for entry in entries {
            let mut bytes = std::vec![5, 0, 0, 0, 0, 0, 0, 0];
            entry.iter().for_each(|n| bytes.extend(n.to_le_bytes()));
            bytes.resize(each, 0xee);
            map.extend(bytes);
        }
        map
    }

    #[test]
    fn a_range_moves_with_its_entry() {
        let entries = [
            [0x1_0000, 0x7000, 4, 0],
            [0x1_0000, 0xffff_0000_0000_0000, 4, RUNTIME],
            [0x9_0000, u64::MAX - 0xfff, 2, RUNTIME],
        ];
        for each in [40, 48] {
            let map = map(&entries, each);
            let to = |start, length| convert(&map, each, start, length);
            assert_eq!(to(0x1_0000, 0x4000), Some(0xffff_0000_0000_0000));
            assert_eq!(to(0x1_3ff8, 8), Some(0xffff_0000_0000_3ff8));
            assert_eq!(to(0x1_3ff8, 9), None);
            assert_eq!(to(0xffff, 8), None);
            // The new address would go past the last one.
            assert_eq!(to(0x9_0000, 0x2000), None);
        }
        assert_eq!(convert(&[0; 39], 40, 0, 0), None);
        assert_eq!(convert(&[0; 40], 8, 0, 0), None);
    }
}

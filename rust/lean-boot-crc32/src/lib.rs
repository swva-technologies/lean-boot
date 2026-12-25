// SPDX-License-Identifier: MIT
//! The CRC-32 of UEFI's tables and of GUID partition tables.
//!
//! The answers come from Lean code, `LeanBoot.Core.Crc32`, that `build.rs` compiles and
//! links. It is proved to compute `LeanBoot.Partition.crc32`.

#![no_std]
#![allow(unsafe_code)]

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The words that the core works in.
const WORDS: usize = 32;

/// The CRC-32 of some bytes.
#[must_use]
pub fn of(bytes: &[u8]) -> u32 {
    of_all(&[bytes])
}

/// The CRC-32 of several pieces, one after the other.
#[must_use]
pub fn of_all(pieces: &[&[u8]]) -> u32 {
    let mut words = [0; WORDS];
    for bytes in pieces {
        let (n, p) = (bytes.len() as u64, words.as_mut_ptr());
        // SAFETY: the core loads only from the `n` bytes and touches only the 32 words. Both
        // facts are proved in Lean. The two cannot overlap, and nothing keeps either pointer.
        unsafe { linked::lean_boot_crc32_update(n, WORDS as u64, bytes.as_ptr(), p) };
    }
    let [sum, ..] = words;
    // It is proved to fit.
    u32::try_from(sum).unwrap_or(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_sums() {
        // The check value that the catalogue of CRC algorithms gives for this one.
        assert_eq!(of(b"123456789"), 0xcbf4_3926);
        assert_eq!(of_all(&[b"1234", b"", b"56789"]), 0xcbf4_3926);
        assert_eq!(of(b""), 0);
    }
}

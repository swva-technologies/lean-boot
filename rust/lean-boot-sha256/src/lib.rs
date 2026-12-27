// SPDX-License-Identifier: MIT
//! SHA-256, of a message that comes in pieces.
//!
//! The answers come from Lean code, `LeanBoot.Sha256.Impl`, that `build.rs` compiles and links. It is
//! proved to compute `LeanBoot.Spec.Sha256.digest` of all pieces together, wherever they are cut.

#![no_std]
#![allow(unsafe_code)]

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The words that the core works in.
const WORDS: usize = 32;

/// A message whose end is still to come.
pub struct Message([u64; WORDS]);

impl Message {
    /// An empty one.
    #[must_use]
    pub fn new() -> Self {
        let mut words = [0; WORDS];
        // SAFETY: the core touches only the 32 words, which is proved in Lean. Nothing keeps the pointer.
        unsafe { linked::lean_boot_sha256_start(WORDS as u64, words.as_mut_ptr()) };
        Self(words)
    }

    /// Goes on with these bytes.
    pub fn add(&mut self, bytes: &[u8]) {
        let (n, p) = (bytes.len() as u64, self.0.as_mut_ptr());
        // SAFETY: the core loads only from the `n` bytes and touches only the 32 words. Both facts
        // are proved in Lean. The two cannot overlap, and nothing keeps either pointer.
        unsafe { linked::lean_boot_sha256_update(n, WORDS as u64, bytes.as_ptr(), p) };
    }

    /// The hash of the message, which ends here.
    #[must_use]
    pub fn hash(mut self) -> [u8; 32] {
        // SAFETY: as in `new`.
        unsafe { linked::lean_boot_sha256_finish(WORDS as u64, self.0.as_mut_ptr()) };
        let mut hash = [0; 32];
        let (places, _) = hash.as_chunks_mut();
        for (place, word) in places.iter_mut().zip(self.0) {
            *place = word.to_le_bytes();
        }
        hash
    }
}

impl Default for Message {
    fn default() -> Self {
        Self::new()
    }
}

/// The hash of several pieces, one after the other.
#[must_use]
pub fn of_all(pieces: &[&[u8]]) -> [u8; 32] {
    let mut message = Message::new();
    for bytes in pieces {
        message.add(bytes);
    }
    message.hash()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The hash of a million times the letter `a`, in pieces of `N` bytes.
    fn million<const N: usize>() -> [u8; 32] {
        let mut message = Message::new();
        for _ in 0..1_000_000_usize.div_euclid(N) {
            message.add(&[b'a'; N]);
        }
        message.hash()
    }

    #[test]
    fn a_million_bytes() {
        // NIST's example of a long message.
        let expected = [
            0xcd, 0xc7, 0x6e, 0x5c, 0x99, 0x14, 0xfb, 0x92, 0x81, 0xa1, 0xc7, 0xe2, 0x84, 0xd7,
            0x3e, 0x67, 0xf1, 0x80, 0x9a, 0x48, 0xa4, 0x97, 0x20, 0x0e, 0x04, 0x6d, 0x39, 0xcc,
            0xc7, 0x11, 0x2c, 0xd0,
        ];
        assert_eq!(million::<1000>(), expected);
        assert_eq!(million::<125>(), expected);
        assert_eq!(million::<8>(), expected);
        assert_eq!(million::<1>(), expected);
    }

    #[test]
    fn pieces_make_one_message() {
        let whole = of_all(&[b"abc"]);
        // NIST's first example.
        assert!(whole.starts_with(&[0xba, 0x78, 0x16, 0xbf]));
        assert_eq!(of_all(&[b"a", b"", b"bc"]), whole);
    }
}

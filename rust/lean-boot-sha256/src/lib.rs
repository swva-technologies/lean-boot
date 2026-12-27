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

    /// A hash as it is written.
    fn hash(text: &str) -> [u8; 32] {
        let mut bytes = [0; 32];
        for (i, byte) in bytes.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).unwrap();
        }
        bytes
    }

    #[test]
    fn a_million_bytes() {
        // NIST's example of a long message: a million times the letter `a`.
        let expected = hash("cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
        for size in [1000, 125, 8, 1] {
            let mut message = Message::new();
            for _ in 0..1_000_000 / size {
                message.add(&[b'a'; 1000][..size]);
            }
            assert_eq!(message.hash(), expected);
        }
    }

    #[test]
    fn pieces_make_one_message() {
        let expected = hash("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(of_all(&[b"abc"]), expected);
        assert_eq!(of_all(&[b"a", b"", b"bc"]), expected);
    }
}

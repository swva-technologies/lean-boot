// SPDX-License-Identifier: MIT
//! Whether a signature is right: SLH-DSA-SHA2-128s of FIPS 205.
//!
//! The answers come from Lean code, `LeanBoot.SlhDsa.Impl`, that `build.rs` compiles and links. It is
//! proved to compute `LeanBoot.Spec.SlhDsa.verify`.

#![no_std]
#![allow(unsafe_code)]

// The core calls the functions that this crate links.
use lean_boot_sha256 as _;

/// The linked call, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The bytes of a signature.
pub const SIGNATURE: usize = 7856;
/// The words that the core works in.
const WORDS: usize = 128;

/// The message, if the bytes are a signature with the message after it, and the signature is right for this key.
///
/// The message is in the standard's inner form. One that is signed as it is, without a context, has two zeros
/// in front of it there.
#[must_use]
pub fn signed<'a>(key: &[u8; 32], bytes: &'a [u8]) -> Option<&'a [u8]> {
    let mut words = [0; WORDS];
    let (parts, _) = key.as_chunks();
    for (word, part) in words.iter_mut().zip(parts) {
        *word = u64::from_le_bytes(*part);
    }
    let (n, p) = (bytes.len() as u64, words.as_mut_ptr());
    // SAFETY: the core loads only from the `n` bytes and touches only the 128 words. Both facts are
    // proved in Lean. The two cannot overlap, and nothing keeps either pointer.
    unsafe { linked::lean_boot_signature_verify(n, WORDS as u64, bytes.as_ptr(), p) };
    let [answer, ..] = words;
    if answer == 1 {
        bytes.get(SIGNATURE..)
    } else {
        None
    }
}

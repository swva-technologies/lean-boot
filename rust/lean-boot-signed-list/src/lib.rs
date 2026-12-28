// SPDX-License-Identifier: MIT
//! Whether a file has the form of a signed list, with a number that is not too low.
//!
//! The answers come from Lean code, `LeanBoot.SignedList.Impl`, that `build.rs` compiles and links. It is
//! proved to compute `LeanBoot.Spec.SignedList.fits`. Whether the signature is right is for another core.

#![no_std]
#![allow(unsafe_code)]

/// The linked call, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The most bytes of a file.
pub const MOST: usize = 16_384;
/// Where the list begins in a file.
pub const LIST: usize = 7880;
/// The words that the core works in.
const WORDS: usize = 32;

/// Whether the file has the form of a signed list, and its number is `lowest` or higher.
#[must_use]
pub fn fits(file: &[u8], lowest: u64) -> bool {
    let mut words = [0; WORDS];
    let [first, ..] = &mut words;
    *first = lowest;
    let (n, p) = (file.len() as u64, words.as_mut_ptr());
    // SAFETY: the core loads only from the `n` bytes and touches only the 32 words. Both facts are
    // proved in Lean. The two cannot overlap, and nothing keeps either pointer.
    unsafe { linked::lean_boot_signed_list_fits(n, WORDS as u64, file.as_ptr(), p) };
    let [answer, ..] = words;
    answer == 1
}

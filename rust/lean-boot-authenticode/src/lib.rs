// SPDX-License-Identifier: MIT
//! Which bytes of a program are hashed.
//!
//! The answers come from Lean code, `LeanBoot.Authenticode.Impl`, that `build.rs` compiles and links. It is
//! proved to compute `LeanBoot.Spec.Authenticode.places`.

#![no_std]
#![allow(unsafe_code)]

/// The linked call, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The words that the core works in.
const WORDS: usize = 32;

/// The places that divide a file. They are in order, and none is past its end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Places {
    /// Where the checksum is, 4 bytes that are not hashed.
    pub checksum: usize,
    /// Where the entry is that says where the signatures are. It is not hashed.
    pub entry: usize,
    /// Where that entry ends. Without one, both are the end of the file.
    pub rest: usize,
    /// Where the signatures start, which are not hashed, or the end of the file.
    pub stop: usize,
}

/// The places of a file, or nothing if it is not a program that can be hashed.
#[must_use]
pub fn places(file: &[u8]) -> Option<Places> {
    let mut words = [0; WORDS];
    let (n, p) = (file.len() as u64, words.as_mut_ptr());
    // SAFETY: the core loads only from the `n` bytes and touches only the 32 words. Both facts are
    // proved in Lean. The two cannot overlap, and nothing keeps either pointer.
    unsafe { linked::lean_boot_authenticode_places(n, WORDS as u64, file.as_ptr(), p) };
    let [refused, checksum, entry, rest, stop, ..] = words;
    if refused != 0 {
        return None;
    }
    Some(Places {
        checksum: usize::try_from(checksum).ok()?,
        entry: usize::try_from(entry).ok()?,
        rest: usize::try_from(rest).ok()?,
        stop: usize::try_from(stop).ok()?,
    })
}

// SPDX-License-Identifier: MIT
//! Whether a list has a hash. The list is in UEFI's format for SHA-256 hashes, as in the variable `db`.
//!
//! The answers come from Lean code, `LeanBoot.HashList.Impl`, that `build.rs` compiles and links. It is
//! proved to compute `LeanBoot.Spec.HashList.allows`.

#![no_std]
#![allow(unsafe_code)]

/// The linked call, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The words that the core works in.
const WORDS: usize = 32;

/// Whether the list has the hash. Bytes in another format are a list with no hash in it.
#[must_use]
pub fn allows(list: &[u8], hash: &[u8; 32]) -> bool {
    let mut words = [0; WORDS];
    let (parts, _) = hash.as_chunks();
    for (word, part) in words.iter_mut().zip(parts) {
        *word = u64::from_le_bytes(*part);
    }
    let (n, p) = (list.len() as u64, words.as_mut_ptr());
    // SAFETY: the core loads only from the `n` bytes and touches only the 32 words. Both facts are
    // proved in Lean. The two cannot overlap, and nothing keeps either pointer.
    unsafe { linked::lean_boot_hashes_allow(n, WORDS as u64, list.as_ptr(), p) };
    let [_, _, _, _, answer, ..] = words;
    answer == 1
}

// SPDX-License-Identifier: MIT
//! What to boot, and in which order.
//!
//! The answers come from Lean code, `LeanBoot.Core.BootOrder`, that `build.rs` compiles and
//! links. It is proved to do what `LeanBoot.Spec.BootOrder` says, and that a boot manager which
//! asks it again after each failure keeps every promise of `LeanBoot.BootOrder.Promise`.

#![no_std]
#![allow(unsafe_code)]

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The words that the core works in.
const WORDS: usize = 32;
/// The first number that means a disk.
const DISKS: u64 = 1 << 32;

/// One thing to try.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Attempt {
    /// The option `Boot####` with this number.
    Option(u16),
    /// The fallback program on this disk.
    Fallback(u64),
}

/// What to try after so many things failed. `next` has the bytes of the variable `BootNext`, and
/// `order` those of `BootOrder`.
#[must_use]
pub fn attempt(next: &[u8], order: &[u8], disks: u64, failed: u64) -> Option<Attempt> {
    let mut words = [0; WORDS];
    let (n, d, w) = (next.len() as u64, order.len() as u64, WORDS as u64);
    let (next, order, p) = (next.as_ptr(), order.as_ptr(), words.as_mut_ptr());
    // SAFETY: the core loads only from the bytes it is given, and touches only the 32 words. Both
    // facts are proved in Lean. None of them overlap, and nothing keeps a pointer.
    unsafe { linked::lean_boot_boot_attempt(n, d, w, disks, failed, next, order, p) };
    let [told, ..] = words;
    match (u16::try_from(told), told.checked_sub(DISKS)) {
        (Ok(number), _) => Some(Attempt::Option(number)),
        (_, Some(disk)) if disk < DISKS => Some(Attempt::Fallback(disk)),
        _ => None,
    }
}

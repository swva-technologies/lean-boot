// SPDX-License-Identifier: MIT
//! Reads load options, the variables `Boot####`.
//!
//! The answers come from Lean code, `LeanBoot.Core.LoadOption`, that `build.rs` compiles and
//! links. It is proved to do what `LeanBoot.Spec.LoadOption` says, and so to keep every promise
//! of `LeanBoot.LoadOption.Promise`.

#![no_std]
#![allow(unsafe_code)]

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The words that the core works in.
const WORDS: usize = 32;

/// Why an option is not started.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It is damaged.
    Damaged,
    /// It is not marked active, or is not one to boot.
    Off,
}

/// What an option says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoadOption<'o> {
    /// The device path of the program, with its end.
    pub path: &'o [u8],
    /// The bytes for the program.
    pub data: &'o [u8],
}

/// Reads an option.
///
/// # Errors
///
/// It must not be started.
pub fn read(option: &[u8]) -> Result<LoadOption<'_>, Refusal> {
    let mut words = [0; WORDS];
    let (n, w) = (option.len() as u64, WORDS as u64);
    // SAFETY: the core loads only from the `n` bytes and touches only the 32 words. Both facts are
    // proved in Lean. The two cannot overlap, and nothing keeps either pointer.
    unsafe { linked::lean_boot_option_read(n, w, option.as_ptr(), words.as_mut_ptr()) };
    let [status, path, path_length, data, data_length, ..] = words;
    let part = |start: u64, length: u64| {
        let start = usize::try_from(start).ok()?;
        let end = start.checked_add(usize::try_from(length).ok()?)?;
        // Both lie inside, which is proved.
        option.get(start..end)
    };
    match status {
        0 => part(path, path_length)
            .zip(part(data, data_length))
            .map(|(path, data)| LoadOption { path, data })
            .ok_or(Refusal::Damaged),
        1 => Err(Refusal::Damaged),
        _ => Err(Refusal::Off),
    }
}

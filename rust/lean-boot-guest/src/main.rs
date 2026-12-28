// SPDX-License-Identifier: MIT
//! A UEFI program that calls every service of the firmware, with good and bad arguments.
//!
//! The firmware's test build loads it from memory and starts it once for each [`Part`]. Its
//! load options say where the console's registers are, which part to do, and where the file of
//! the program is, so that it can load itself again. Everything here that is not a firmware
//! service is the test's own, so this file is no example of how to write a program.

#![cfg_attr(target_os = "uefi", no_std, no_main)]
// A test may stop with a panic, and most of it is calls that Rust cannot check.
#![allow(
    unsafe_code,
    clippy::arithmetic_side_effects,
    clippy::cast_possible_truncation,
    clippy::indexing_slicing
)]

#[cfg(target_os = "uefi")]
mod child;
#[cfg(target_os = "uefi")]
mod devices;
#[cfg(target_os = "uefi")]
mod drivers;
#[cfg(target_os = "uefi")]
mod events;
#[cfg(target_os = "uefi")]
mod faults;
#[cfg(target_os = "uefi")]
mod files;
#[cfg(target_os = "uefi")]
mod guest;
#[cfg(target_os = "uefi")]
mod handles;
#[cfg(target_os = "uefi")]
mod images;
#[cfg(target_os = "uefi")]
mod lasting;
#[cfg(target_os = "uefi")]
mod leave;
#[cfg(target_os = "uefi")]
mod memory;
#[cfg(target_os = "uefi")]
mod moved;
#[cfg(target_os = "uefi")]
mod options;
#[cfg(target_os = "uefi")]
mod packages;
#[cfg(target_os = "uefi")]
mod paths;
#[cfg(target_os = "uefi")]
mod secure;
#[cfg(target_os = "uefi")]
mod tables;
#[cfg(target_os = "uefi")]
mod variables;

/// The program runs only under UEFI. On the host there is nothing to do.
#[cfg(not(target_os = "uefi"))]
fn main() {}

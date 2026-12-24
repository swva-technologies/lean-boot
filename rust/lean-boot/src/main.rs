// SPDX-License-Identifier: MIT
//! lean-boot: UEFI firmware that runs inside Odo's guests, at EL1.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod pages;
#[cfg(target_os = "none")]
mod registers;
#[cfg(target_os = "none")]
mod start;

/// The firmware runs only in a guest. On the host there is nothing to do.
#[cfg(not(target_os = "none"))]
fn main() {}

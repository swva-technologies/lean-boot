// SPDX-License-Identifier: MIT
//! The part of the firmware that stays for the operating system. The build of the firmware links
//! it alone, into a file of plain bytes, and puts that file into the image.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod part;

/// The part runs only in a guest. On the host there is nothing to do.
#[cfg(not(target_os = "none"))]
fn main() {}

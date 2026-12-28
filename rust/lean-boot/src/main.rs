// SPDX-License-Identifier: MIT
//! lean-boot: UEFI firmware that runs inside Odo's guests, at EL1.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod block;
#[cfg(target_os = "none")]
mod calls;
#[cfg(target_os = "none")]
mod collation;
#[cfg(target_os = "none")]
mod controllers;
#[cfg(target_os = "none")]
mod dates;
#[cfg(target_os = "none")]
mod devices;
#[cfg(target_os = "none")]
mod files;
#[cfg(target_os = "none")]
mod filesystems;
#[cfg(target_os = "none")]
mod hii;
#[cfg(target_os = "none")]
mod images;
#[cfg(target_os = "none")]
mod kept;
#[cfg(target_os = "none")]
mod manager;
#[cfg(target_os = "none")]
mod pages;
#[cfg(target_os = "none")]
mod path_services;
#[cfg(target_os = "none")]
mod pointers;
#[cfg(target_os = "none")]
mod processor;
#[cfg(target_os = "none")]
mod protocols;
#[cfg(target_os = "none")]
mod random;
#[cfg(target_os = "none")]
mod registers;
#[cfg(target_os = "none")]
mod runtime;
#[cfg(target_os = "none")]
mod secure_boot;
#[cfg(target_os = "none")]
mod services;
#[cfg(target_os = "none")]
mod shared;
#[cfg(target_os = "none")]
mod start;
#[cfg(target_os = "none")]
mod state;
#[cfg(target_os = "none")]
mod strings;
#[cfg(target_os = "none")]
mod system;
#[cfg(target_os = "none")]
mod terminal;
#[cfg(target_os = "none")]
mod time;

/// The firmware runs only in a guest. On the host there is nothing to do.
#[cfg(not(target_os = "none"))]
fn main() {}

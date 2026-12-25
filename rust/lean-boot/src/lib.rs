// SPDX-License-Identifier: MIT
//! The parts of the firmware that touch neither the processor nor a device, so that they
//! also run in tests on the host.

#![no_std]
#![forbid(unsafe_code)]

pub mod events;
pub mod fault;
pub mod memory;
pub mod opens;
pub mod order;
pub mod packages;
pub mod partitions;
pub mod paths;
pub mod plan;
pub mod ring;
pub mod text;
pub mod virtio;
pub mod volumes;

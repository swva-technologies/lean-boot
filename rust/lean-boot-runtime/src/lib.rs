// SPDX-License-Identifier: MIT
//! What the runtime part and the rest of the firmware share: how the part's memory is laid out,
//! and what its services do.
//!
//! The part is a program of its own, which the firmware puts into memory that stays. Its code
//! comes first, and its data at [`DATA`]. While boot services run, each runtime service leads
//! through the part to a function of the firmware, which checks every pointer. Afterwards the
//! part answers by itself, and nothing else of the firmware is used.

#![no_std]
#![forbid(unsafe_code)]

pub mod addresses;
pub mod services;

use lean_boot_uefi::Address;
use lean_boot_uefi::tables::{ConfigurationTable, Header, RuntimeServices, SystemTable};
use lean_boot_variables::{Store, WORDS};

/// Where the data of the part begins. Its code and its constants are before.
pub const DATA: u64 = 0x1_0000;
/// How many bytes the part takes.
pub const SIZE: u64 = 0x3_0000;
/// Where in the data that begins which programs may not touch.
pub const OWN: u64 = 0x1000;
/// The most configuration tables.
pub const TABLES: usize = 32;
/// Who made the firmware.
pub const VENDOR: &[u8] = b"lean-boot\0";
/// How many runtime services there are.
pub const SERVICES: usize = 14;

/// What the file of the part begins with: where each runtime service is, from the start of the
/// part, in the order of the table.
pub type Places = [u32; SERVICES];

/// The runtime services with their functions as addresses.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct Runtime {
    pub header: Header,
    pub functions: [Address; SERVICES],
}
const _: () = assert!(size_of::<Runtime>() == size_of::<RuntimeServices>());

/// `EFI_RT_PROPERTIES_TABLE`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(missing_docs)]
pub struct Properties {
    pub version: u16,
    pub length: u16,
    pub supported: u32,
}

impl Properties {
    /// What works after boot services have ended: reading variables, new addresses, and the
    /// reset.
    pub const AFTER: Self = Self {
        version: 1,
        length: 8,
        supported: 0x25b0,
    };
}

/// The tables, at [`DATA`].
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct Tables {
    pub system: SystemTable,
    pub runtime: Runtime,
    pub properties: Properties,
    pub configuration: [ConfigurationTable; TABLES],
    pub vendor: [u16; VENDOR.len()],
}
const _: () = assert!(size_of::<Tables>() as u64 <= OWN);

/// How the machine is turned off.
pub mod psci {
    /// Nobody knows.
    pub const UNKNOWN: u64 = 0;
    /// By `hvc`.
    pub const HVC: u64 = 1;
    /// By `smc`.
    pub const SMC: u64 = 2;
}

/// What the part remembers, [`OWN`] bytes after its tables. At first all of it is 0.
#[repr(C)]
#[derive(Debug)]
pub struct Own {
    /// The functions of the firmware to call instead, while boot services run. Then they are 0.
    pub hooks: [Address; SERVICES],
    /// How to call PSCI, as [`psci`] has it.
    pub psci: u64,
    /// Whether boot services have ended.
    pub ended: u64,
    /// Whether the addresses have changed.
    pub moved: u64,
    /// The variables.
    pub variables: Store<WORDS>,
}
const _: () = assert!(DATA + OWN + size_of::<Own>() as u64 <= SIZE);

/// The memory of whoever calls a service.
pub trait Memory {
    /// Some bytes, to read.
    ///
    /// # Errors
    ///
    /// They may not be read.
    fn bytes(&self, at: Address, length: u64) -> Result<&[u8], lean_boot_uefi::Status>;

    /// Some bytes, to write.
    ///
    /// # Errors
    ///
    /// They may not be written.
    fn bytes_mut(&mut self, at: Address, length: u64) -> Result<&mut [u8], lean_boot_uefi::Status>;
}

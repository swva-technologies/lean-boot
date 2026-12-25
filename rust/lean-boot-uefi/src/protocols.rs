// SPDX-License-Identifier: MIT
//! Protocols, and what else a GUID names.

use crate::{Address, Guid, Handle, Status};

/// `EFI_LOADED_IMAGE_PROTOCOL_GUID` (section 9.1).
pub const LOADED_IMAGE: Guid = Guid::new(
    0x5b1b_31a1,
    0x9562,
    0x11d2,
    [0x8e, 0x3f, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
);
/// `EFI_LOADED_IMAGE_DEVICE_PATH_PROTOCOL_GUID` (section 9.2).
pub const LOADED_IMAGE_DEVICE_PATH: Guid = Guid::new(
    0xbc62_157e,
    0x3e33,
    0x4fec,
    [0x99, 0x20, 0x2d, 0x3b, 0x36, 0xd7, 0x50, 0xdf],
);
/// `EFI_DEVICE_PATH_PROTOCOL_GUID` (section 10.2).
pub const DEVICE_PATH: Guid = Guid::new(
    0x0957_6e91,
    0x6d3f,
    0x11d2,
    [0x8e, 0x39, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
);
/// `EFI_DRIVER_BINDING_PROTOCOL_GUID` (section 11.1).
pub const DRIVER_BINDING: Guid = Guid::new(
    0x18a0_31ab,
    0xb443,
    0x4d1a,
    [0xa5, 0xc0, 0x0c, 0x09, 0x26, 0x1e, 0x9f, 0x71],
);
/// `EFI_DTB_TABLE_GUID`: the device tree as a configuration table (section 4.6.1.3).
pub const DEVICE_TREE_TABLE: Guid = Guid::new(
    0xb1b6_21d5,
    0xf19c,
    0x41a5,
    [0x83, 0x0b, 0xd9, 0x15, 0x2c, 0x69, 0xaa, 0xe0],
);
/// `EFI_RT_PROPERTIES_TABLE_GUID`: which runtime services there are (section 4.6.2).
pub const RUNTIME_PROPERTIES_TABLE: Guid = Guid::new(
    0xeb66_918a,
    0x7eef,
    0x402a,
    [0x84, 0x2e, 0x93, 0x1d, 0x21, 0xc3, 0x8a, 0xe9],
);

/// `EFI_MEMORY_ATTRIBUTES_TABLE_GUID` (section 4.6.4).
pub const MEMORY_ATTRIBUTES_TABLE: Guid = Guid::new(
    0xdcfa_911d,
    0x26eb,
    0x469f,
    [0xa2, 0x20, 0x38, 0xb7, 0xdc, 0x46, 0x12, 0x20],
);

/// `EFI_LOADED_IMAGE_PROTOCOL`: what a program can learn about itself.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct LoadedImage {
    pub revision: u32,
    pub padding: u32,
    pub parent: Handle,
    pub system_table: Address,
    pub device: Handle,
    pub file_path: Address,
    pub reserved: Address,
    pub options_size: u32,
    pub padding_2: u32,
    pub options: Address,
    pub base: Address,
    pub size: u64,
    pub code_type: u32,
    pub data_type: u32,
    pub unload: Address,
}

impl LoadedImage {
    /// `EFI_LOADED_IMAGE_PROTOCOL_REVISION`.
    pub const REVISION: u32 = 0x1000;
}

/// `EFI_DRIVER_BINDING_PROTOCOL`: how a driver is offered a controller. The first three are
/// functions.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct DriverBinding {
    pub supported: Address,
    pub start: Address,
    pub stop: Address,
    pub version: u32,
    pub padding: u32,
    pub image: Handle,
    pub driver: Handle,
}

/// `Supported` and `Start` of a driver: itself, the controller, and the rest of a path.
pub type Offer = unsafe extern "efiapi" fn(Address, Handle, Address) -> Status;
/// `Stop` of a driver: itself, the controller, and a list of the children to stop.
pub type Stop = unsafe extern "efiapi" fn(Address, Handle, u64, Address) -> Status;
/// `Unload` of a loaded program.
pub type Unload = unsafe extern "efiapi" fn(Handle) -> Status;

const _: () = assert!(size_of::<LoadedImage>() == 96);
const _: () = assert!(core::mem::offset_of!(LoadedImage, options) == 56);
const _: () = assert!(core::mem::offset_of!(LoadedImage, unload) == 88);
const _: () = assert!(size_of::<DriverBinding>() == 48);

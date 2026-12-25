// SPDX-License-Identifier: MIT
//! The protocols of files, of programs that come from elsewhere, and of the order of letters.
//! `this` is always the address of the protocol itself.

use crate::{Address, Guid, Status};

/// `EFI_SIMPLE_FILE_SYSTEM_PROTOCOL_GUID` (section 13.4).
pub const FILE_SYSTEM: Guid = Guid::new(
    0x964e_5b22,
    0x6459,
    0x11d2,
    [0x8e, 0x39, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
);
/// `EFI_FILE_INFO_ID` (section 13.5).
pub const FILE_INFO: Guid = Guid::new(
    0x0957_6e92,
    0x6d3f,
    0x11d2,
    [0x8e, 0x39, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
);
/// `EFI_FILE_SYSTEM_INFO_ID`.
pub const FILE_SYSTEM_INFO: Guid = Guid::new(
    0x0957_6e93,
    0x6d3f,
    0x11d2,
    [0x8e, 0x39, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
);
/// `EFI_FILE_SYSTEM_VOLUME_LABEL_ID`.
pub const VOLUME_LABEL: Guid = Guid::new(
    0xdb47_d7d3,
    0xfe81,
    0x11d3,
    [0x9a, 0x35, 0x00, 0x90, 0x27, 0x3f, 0xc1, 0x4d],
);
/// `EFI_LOAD_FILE_PROTOCOL_GUID` (section 13.1).
pub const LOAD_FILE: Guid = Guid::new(
    0x56ec_3091,
    0x954c,
    0x11d2,
    [0x8e, 0x3f, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
);
/// `EFI_LOAD_FILE2_PROTOCOL_GUID` (section 13.2).
pub const LOAD_FILE_2: Guid = Guid::new(
    0x4006_c0c1,
    0xfcb3,
    0x403e,
    [0x99, 0x6d, 0x4a, 0x6c, 0x87, 0x24, 0xe0, 0x6d],
);
/// `EFI_UNICODE_COLLATION_PROTOCOL2_GUID` (section 13.12).
pub const COLLATION: Guid = Guid::new(
    0xa4c7_51fc,
    0x23ae,
    0x4c3e,
    [0x92, 0xe9, 0x49, 0x64, 0xcf, 0x63, 0xf3, 0x49],
);

/// `EFI_SIMPLE_FILE_SYSTEM_PROTOCOL`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct FileSystem {
    pub revision: u64,
    pub open_volume: unsafe extern "efiapi" fn(this: Address, root: Address) -> Status,
}
const _: () = assert!(size_of::<FileSystem>() == 16);

impl FileSystem {
    /// `EFI_SIMPLE_FILE_SYSTEM_PROTOCOL_REVISION`.
    pub const REVISION: u64 = 0x1_0000;
}

/// `EFI_FILE_PROTOCOL`, without the functions that its second revision adds.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct File {
    pub revision: u64,
    pub open: unsafe extern "efiapi" fn(
        this: Address,
        place: Address,
        name: Address,
        mode: u64,
        attributes: u64,
    ) -> Status,
    pub close: unsafe extern "efiapi" fn(this: Address) -> Status,
    pub delete: unsafe extern "efiapi" fn(this: Address) -> Status,
    pub read: unsafe extern "efiapi" fn(this: Address, size: Address, data: Address) -> Status,
    pub write: unsafe extern "efiapi" fn(this: Address, size: Address, data: Address) -> Status,
    pub get_position: unsafe extern "efiapi" fn(this: Address, place: Address) -> Status,
    pub set_position: unsafe extern "efiapi" fn(this: Address, position: u64) -> Status,
    pub get_info: unsafe extern "efiapi" fn(
        this: Address,
        sort: Address,
        size: Address,
        info: Address,
    ) -> Status,
    pub set_info:
        unsafe extern "efiapi" fn(this: Address, sort: Address, size: u64, info: Address) -> Status,
    pub flush: unsafe extern "efiapi" fn(this: Address) -> Status,
}
const _: () = assert!(size_of::<File>() == 88);

impl File {
    /// `EFI_FILE_PROTOCOL_REVISION`.
    pub const REVISION: u64 = 0x1_0000;
    /// `EFI_FILE_MODE_READ`.
    pub const READ: u64 = 1;
    /// `EFI_FILE_MODE_WRITE`.
    pub const WRITE: u64 = 2;
    /// `EFI_FILE_MODE_CREATE`.
    pub const CREATE: u64 = 1 << 63;
}

/// `EFI_TIME` (section 8.3).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(missing_docs)]
pub struct Time {
    pub year: u16,
    pub month: u8,
    pub day: u8,
    pub hour: u8,
    pub minute: u8,
    pub second: u8,
    pub padding: u8,
    pub nanosecond: u32,
    pub time_zone: i16,
    pub daylight: u8,
    pub padding_2: u8,
}
const _: () = assert!(size_of::<Time>() == 16);

impl Time {
    /// `EFI_UNSPECIFIED_TIMEZONE`: the time is a local one.
    pub const LOCAL: i16 = 0x7ff;
}

/// `EFI_FILE_INFO`, up to the name that follows it.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct FileInfo {
    /// The bytes of all of it, with the name.
    pub size: u64,
    pub file_size: u64,
    pub physical_size: u64,
    pub created: Time,
    pub read: Time,
    pub written: Time,
    pub attributes: u64,
}
const _: () = assert!(size_of::<FileInfo>() == 80);

/// `EFI_FILE_SYSTEM_INFO`, up to the label that follows it at [`FileSystemInfo::BYTES`].
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct FileSystemInfo {
    /// The bytes of all of it, with the label.
    pub size: u64,
    pub read_only: u8,
    pub padding: [u8; 7],
    pub volume_size: u64,
    pub free_space: u64,
    pub block_size: u32,
    /// The label starts here.
    pub label: [u16; 2],
}
const _: () = assert!(size_of::<FileSystemInfo>() == 40);

impl FileSystemInfo {
    /// How many bytes come before the label.
    pub const BYTES: usize = 36;
}

/// `EFI_LOAD_FILE_PROTOCOL` and `EFI_LOAD_FILE2_PROTOCOL`: their only function.
pub type LoadFile = unsafe extern "efiapi" fn(
    this: Address,
    path: Address,
    boot_policy: u8,
    size: Address,
    data: Address,
) -> Status;

/// `EFI_UNICODE_COLLATION_PROTOCOL`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct Collation {
    pub compare: unsafe extern "efiapi" fn(this: Address, first: Address, second: Address) -> i64,
    pub matches: unsafe extern "efiapi" fn(this: Address, text: Address, pattern: Address) -> u8,
    pub lower: unsafe extern "efiapi" fn(this: Address, text: Address),
    pub upper: unsafe extern "efiapi" fn(this: Address, text: Address),
    pub from_fat: unsafe extern "efiapi" fn(this: Address, size: u64, fat: Address, text: Address),
    pub to_fat:
        unsafe extern "efiapi" fn(this: Address, text: Address, size: u64, fat: Address) -> u8,
    /// The languages, as text of single bytes.
    pub languages: Address,
}
const _: () = assert!(size_of::<Collation>() == 56);
const _: () = assert!(core::mem::offset_of!(FileSystemInfo, label) == FileSystemInfo::BYTES);

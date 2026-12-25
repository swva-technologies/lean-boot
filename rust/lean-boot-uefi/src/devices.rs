// SPDX-License-Identifier: MIT
//! The protocols of disks, consoles, random numbers and device paths. `this` is always the
//! address of the protocol itself.

use crate::{Address, Event, Guid, Status};

/// `EFI_BLOCK_IO_PROTOCOL_GUID` (section 13.9).
pub const BLOCK_IO: Guid = Guid::new(
    0x964e_5b21,
    0x6459,
    0x11d2,
    [0x8e, 0x39, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
);
/// `EFI_SIMPLE_TEXT_INPUT_PROTOCOL_GUID` (section 12.3).
pub const TEXT_INPUT: Guid = Guid::new(
    0x3874_77c1,
    0x69c7,
    0x11d2,
    [0x8e, 0x39, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
);
/// `EFI_SIMPLE_TEXT_INPUT_EX_PROTOCOL_GUID` (section 12.2).
pub const TEXT_INPUT_EX: Guid = Guid::new(
    0xdd9e_7534,
    0x7762,
    0x4698,
    [0x8c, 0x14, 0xf5, 0x85, 0x17, 0xa6, 0x25, 0xaa],
);
/// `EFI_SIMPLE_TEXT_OUTPUT_PROTOCOL_GUID` (section 12.4).
pub const TEXT_OUTPUT: Guid = Guid::new(
    0x3874_77c2,
    0x69c7,
    0x11d2,
    [0x8e, 0x39, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b],
);
/// `EFI_RNG_PROTOCOL_GUID` (section 37.5).
pub const RANDOM: Guid = Guid::new(
    0x3152_bca5,
    0xeade,
    0x433d,
    [0x86, 0x2e, 0xc0, 0x1c, 0xdc, 0x29, 0x1f, 0x44],
);
/// `EFI_RNG_ALGORITHM_RAW`: bytes as their source gives them.
pub const RANDOM_RAW: Guid = Guid::new(
    0xe431_76d7,
    0xb6e8,
    0x4827,
    [0xb7, 0x84, 0x7f, 0xfd, 0xc4, 0xb6, 0x85, 0x61],
);
/// `EFI_DEVICE_PATH_UTILITIES_PROTOCOL_GUID` (section 10.5).
pub const PATH_UTILITIES: Guid = Guid::new(
    0x0379_be4e,
    0xd706,
    0x437d,
    [0xb0, 0x37, 0xed, 0xb8, 0x2f, 0xb7, 0x72, 0xa4],
);
/// `EFI_DEVICE_PATH_TO_TEXT_PROTOCOL_GUID` (section 10.6).
pub const PATH_TO_TEXT: Guid = Guid::new(
    0x8b84_3e20,
    0x8132,
    0x4852,
    [0x90, 0xcc, 0x55, 0x1a, 0x4e, 0x4a, 0x7f, 0x1c],
);

/// `EFI_BLOCK_IO_MEDIA`: what is in a drive. The fields of one byte are truth values.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct Media {
    pub id: u32,
    pub removable: u8,
    pub present: u8,
    pub partition: u8,
    pub read_only: u8,
    pub write_caching: u8,
    pub padding: [u8; 3],
    pub block_size: u32,
    pub alignment: u32,
    pub padding_2: u32,
    pub last_block: u64,
    pub lowest_aligned: u64,
    pub blocks_per_physical: u32,
    pub transfer_granularity: u32,
}
const _: () = assert!(size_of::<Media>() == 48);

/// `EFI_BLOCK_IO_PROTOCOL`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct BlockIo {
    pub revision: u64,
    pub media: Address,
    pub reset: unsafe extern "efiapi" fn(this: Address, extended: u8) -> Status,
    pub read: unsafe extern "efiapi" fn(
        this: Address,
        media: u32,
        first: u64,
        size: u64,
        data: Address,
    ) -> Status,
    pub write: unsafe extern "efiapi" fn(
        this: Address,
        media: u32,
        first: u64,
        size: u64,
        data: Address,
    ) -> Status,
    pub flush: unsafe extern "efiapi" fn(this: Address) -> Status,
}
const _: () = assert!(size_of::<BlockIo>() == 48);

impl BlockIo {
    /// `EFI_BLOCK_IO_PROTOCOL_REVISION3`, the first with every field of [`Media`].
    pub const REVISION: u64 = 0x2001f;
}

/// `EFI_INPUT_KEY`: a key without a character, or a character.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct InputKey {
    pub scan: u16,
    pub char: u16,
}
const _: () = assert!(size_of::<InputKey>() == 4);

/// `EFI_KEY_DATA`: a key, and what else was held down or switched on.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct KeyData {
    pub key: InputKey,
    pub shift: u32,
    pub toggle: u8,
    pub padding: [u8; 3],
}
const _: () = assert!(size_of::<KeyData>() == 12);

/// `EFI_SIMPLE_TEXT_INPUT_PROTOCOL`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct TextInput {
    pub reset: unsafe extern "efiapi" fn(this: Address, extended: u8) -> Status,
    pub read_key: unsafe extern "efiapi" fn(this: Address, key: Address) -> Status,
    pub wait_for_key: Event,
}
const _: () = assert!(size_of::<TextInput>() == 24);

/// `EFI_SIMPLE_TEXT_INPUT_EX_PROTOCOL`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct TextInputEx {
    pub reset: unsafe extern "efiapi" fn(this: Address, extended: u8) -> Status,
    pub read_key: unsafe extern "efiapi" fn(this: Address, data: Address) -> Status,
    pub wait_for_key: Event,
    pub set_state: unsafe extern "efiapi" fn(this: Address, state: Address) -> Status,
    pub register_key_notify: unsafe extern "efiapi" fn(
        this: Address,
        data: Address,
        function: Address,
        handle: Address,
    ) -> Status,
    pub unregister_key_notify: unsafe extern "efiapi" fn(this: Address, handle: Address) -> Status,
}
const _: () = assert!(size_of::<TextInputEx>() == 48);

/// `EFI_SIMPLE_TEXT_OUTPUT_MODE`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct OutputMode {
    pub most: i32,
    pub mode: i32,
    pub attribute: i32,
    pub column: i32,
    pub row: i32,
    pub cursor: u8,
    pub padding: [u8; 3],
}
const _: () = assert!(size_of::<OutputMode>() == 24);

/// `EFI_SIMPLE_TEXT_OUTPUT_PROTOCOL`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct TextOutput {
    pub reset: unsafe extern "efiapi" fn(this: Address, extended: u8) -> Status,
    pub output: unsafe extern "efiapi" fn(this: Address, text: Address) -> Status,
    pub test: unsafe extern "efiapi" fn(this: Address, text: Address) -> Status,
    pub query_mode: unsafe extern "efiapi" fn(
        this: Address,
        mode: u64,
        columns: Address,
        rows: Address,
    ) -> Status,
    pub set_mode: unsafe extern "efiapi" fn(this: Address, mode: u64) -> Status,
    pub set_attribute: unsafe extern "efiapi" fn(this: Address, attribute: u64) -> Status,
    pub clear: unsafe extern "efiapi" fn(this: Address) -> Status,
    pub set_cursor: unsafe extern "efiapi" fn(this: Address, column: u64, row: u64) -> Status,
    pub show_cursor: unsafe extern "efiapi" fn(this: Address, visible: u8) -> Status,
    pub mode: Address,
}
const _: () = assert!(size_of::<TextOutput>() == 80);

/// `EFI_RNG_PROTOCOL`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct Random {
    pub get_info: unsafe extern "efiapi" fn(this: Address, size: Address, list: Address) -> Status,
    pub get_bytes: unsafe extern "efiapi" fn(
        this: Address,
        algorithm: Address,
        length: u64,
        value: Address,
    ) -> Status,
}
const _: () = assert!(size_of::<Random>() == 16);

/// `EFI_DEVICE_PATH_UTILITIES_PROTOCOL`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct PathUtilities {
    pub size: unsafe extern "efiapi" fn(path: Address) -> u64,
    pub duplicate: unsafe extern "efiapi" fn(path: Address) -> Address,
    pub append_path: unsafe extern "efiapi" fn(first: Address, second: Address) -> Address,
    pub append_node: unsafe extern "efiapi" fn(path: Address, node: Address) -> Address,
    pub append_instance: unsafe extern "efiapi" fn(path: Address, instance: Address) -> Address,
    pub next_instance: unsafe extern "efiapi" fn(place: Address, size: Address) -> Address,
    pub is_multiple: unsafe extern "efiapi" fn(path: Address) -> u8,
    pub create_node: unsafe extern "efiapi" fn(kind: u8, sub: u8, length: u16) -> Address,
}
const _: () = assert!(size_of::<PathUtilities>() == 64);

/// `EFI_DEVICE_PATH_TO_TEXT_PROTOCOL`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct PathToText {
    pub node: unsafe extern "efiapi" fn(node: Address, display_only: u8, shortcuts: u8) -> Address,
    pub path: unsafe extern "efiapi" fn(path: Address, display_only: u8, shortcuts: u8) -> Address,
}
const _: () = assert!(size_of::<PathToText>() == 16);

/// The function of a key that a program has registered for. It gets the address of a [`KeyData`].
pub type KeyNotify = unsafe extern "efiapi" fn(Address) -> Status;

const _: () = assert!(core::mem::offset_of!(Media, last_block) == 24);

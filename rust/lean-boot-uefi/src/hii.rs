// SPDX-License-Identifier: MIT
//! The protocols for what a program shows to a person: its strings, and the database that holds
//! them (UEFI 2.11, chapters 33 and 34).

use crate::{Address, Event, Guid, Handle, Status};

/// `EFI_HII_DATABASE_PROTOCOL_GUID`.
pub const DATABASE: Guid = Guid::new(
    0xef9f_c172,
    0xa1b2,
    0x4693,
    [0xb3, 0x27, 0x6d, 0x32, 0xfc, 0x41, 0x60, 0x42],
);
/// `EFI_HII_STRING_PROTOCOL_GUID`.
pub const STRING: Guid = Guid::new(
    0x0fd9_6974,
    0x23aa,
    0x4cdc,
    [0xb9, 0xcb, 0x98, 0xd1, 0x77, 0x50, 0x32, 0x2a],
);

/// An `EFI_HII_HANDLE`: which list of packages. It is a number and points to nothing.
pub type List = u64;

/// The kinds of packages that are read here.
pub mod kind {
    /// `EFI_HII_PACKAGE_TYPE_ALL`, which stands for every kind.
    pub const ALL: u8 = 0;
    /// `EFI_HII_PACKAGE_TYPE_GUID`: a GUID says what the package is.
    pub const GUID: u8 = 1;
    /// `EFI_HII_PACKAGE_STRINGS`.
    pub const STRINGS: u8 = 4;
    /// `EFI_HII_PACKAGE_FONTS`, which holds one font.
    pub const FONT: u8 = 5;
    /// `EFI_HII_PACKAGE_DEVICE_PATH`.
    pub const DEVICE_PATH: u8 = 8;
    /// `EFI_HII_PACKAGE_KEYBOARD_LAYOUT`.
    pub const KEYBOARD: u8 = 9;
    /// `EFI_HII_PACKAGE_END`, which ends a list.
    pub const END: u8 = 0xdf;
}

/// What a function hears of: the values of `EFI_HII_DATABASE_NOTIFY_TYPE`.
pub mod news {
    /// A package came with a new list.
    pub const NEW: u64 = 1;
    /// A package is about to go.
    pub const REMOVE: u64 = 2;
    /// A package is about to be exported.
    pub const EXPORT: u64 = 4;
    /// A package came with an update.
    pub const ADD: u64 = 8;
}

/// `EFI_HII_DATABASE_NOTIFY`.
pub type PackageNotify = unsafe extern "efiapi" fn(
    kind: u8,
    guid: Address,
    package: Address,
    list: List,
    news: u64,
) -> Status;

/// `EFI_HII_DATABASE_PROTOCOL`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct Database {
    pub new: unsafe extern "efiapi" fn(
        this: Address,
        packages: Address,
        driver: Handle,
        list: Address,
    ) -> Status,
    pub remove: unsafe extern "efiapi" fn(this: Address, list: List) -> Status,
    pub update: unsafe extern "efiapi" fn(this: Address, list: List, packages: Address) -> Status,
    pub lists: unsafe extern "efiapi" fn(
        this: Address,
        kind: u8,
        guid: Address,
        size: Address,
        lists: Address,
    ) -> Status,
    pub export: unsafe extern "efiapi" fn(
        this: Address,
        list: List,
        size: Address,
        buffer: Address,
    ) -> Status,
    pub register: unsafe extern "efiapi" fn(
        this: Address,
        kind: u8,
        guid: Address,
        function: Address,
        news: u64,
        handle: Address,
    ) -> Status,
    pub unregister: unsafe extern "efiapi" fn(this: Address, handle: Event) -> Status,
    pub layouts:
        unsafe extern "efiapi" fn(this: Address, size: Address, layouts: Address) -> Status,
    pub get_layout: unsafe extern "efiapi" fn(
        this: Address,
        layout: Address,
        size: Address,
        buffer: Address,
    ) -> Status,
    pub set_layout: unsafe extern "efiapi" fn(this: Address, layout: Address) -> Status,
    pub driver: unsafe extern "efiapi" fn(this: Address, list: List, driver: Address) -> Status,
}
const _: () = assert!(size_of::<Database>() == 88);

/// `EFI_HII_STRING_PROTOCOL`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct Strings {
    pub new: unsafe extern "efiapi" fn(
        this: Address,
        list: List,
        number: Address,
        language: Address,
        language_name: Address,
        text: Address,
        font: Address,
    ) -> Status,
    pub get: unsafe extern "efiapi" fn(
        this: Address,
        language: Address,
        list: List,
        number: u16,
        text: Address,
        size: Address,
        font: Address,
    ) -> Status,
    pub set: unsafe extern "efiapi" fn(
        this: Address,
        list: List,
        number: u16,
        language: Address,
        text: Address,
        font: Address,
    ) -> Status,
    pub languages: unsafe extern "efiapi" fn(
        this: Address,
        list: List,
        languages: Address,
        size: Address,
    ) -> Status,
    pub secondary: unsafe extern "efiapi" fn(
        this: Address,
        list: List,
        primary: Address,
        languages: Address,
        size: Address,
    ) -> Status,
}
const _: () = assert!(size_of::<Strings>() == 40);

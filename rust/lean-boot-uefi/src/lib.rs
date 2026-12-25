// SPDX-License-Identifier: MIT
//! The interface of UEFI, written from the UEFI Specification 2.11.
//!
//! A pointer that crosses the interface is an [`Address`], a plain number: the firmware does
//! not trust one before it has checked it. Sizes that depend on the specification's `UINTN`
//! are `u64`, as they are on AArch64.

#![no_std]
#![forbid(unsafe_code)]

pub mod devices;
pub mod files;
pub mod hii;
pub mod protocols;
pub mod tables;

/// The value of a pointer.
pub type Address = u64;

/// An `EFI_HANDLE`. It is a number and points to nothing.
pub type Handle = u64;

/// An `EFI_EVENT`. It is a number and points to nothing.
pub type Event = u64;

/// An `EFI_STATUS` (appendix D).
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub struct Status(pub u64);

impl Status {
    /// `EFI_SUCCESS`.
    pub const SUCCESS: Self = Self(0);
    /// `EFI_LOAD_ERROR`.
    pub const LOAD_ERROR: Self = Self::error(1);
    /// `EFI_INVALID_PARAMETER`.
    pub const INVALID_PARAMETER: Self = Self::error(2);
    /// `EFI_UNSUPPORTED`.
    pub const UNSUPPORTED: Self = Self::error(3);
    /// `EFI_BAD_BUFFER_SIZE`.
    pub const BAD_BUFFER_SIZE: Self = Self::error(4);
    /// `EFI_BUFFER_TOO_SMALL`.
    pub const BUFFER_TOO_SMALL: Self = Self::error(5);
    /// `EFI_NOT_READY`.
    pub const NOT_READY: Self = Self::error(6);
    /// `EFI_DEVICE_ERROR`.
    pub const DEVICE_ERROR: Self = Self::error(7);
    /// `EFI_WRITE_PROTECTED`.
    pub const WRITE_PROTECTED: Self = Self::error(8);
    /// `EFI_OUT_OF_RESOURCES`.
    pub const OUT_OF_RESOURCES: Self = Self::error(9);
    /// `EFI_VOLUME_CORRUPTED`.
    pub const VOLUME_CORRUPTED: Self = Self::error(10);
    /// `EFI_MEDIA_CHANGED`.
    pub const MEDIA_CHANGED: Self = Self::error(13);
    /// `EFI_NOT_FOUND`.
    pub const NOT_FOUND: Self = Self::error(14);
    /// `EFI_ACCESS_DENIED`.
    pub const ACCESS_DENIED: Self = Self::error(15);
    /// `EFI_ABORTED`.
    pub const ABORTED: Self = Self::error(21);
    /// `EFI_INVALID_LANGUAGE`.
    pub const INVALID_LANGUAGE: Self = Self::error(32);
    /// `EFI_NO_MAPPING`.
    pub const NO_MAPPING: Self = Self::error(17);
    /// `EFI_ALREADY_STARTED`.
    pub const ALREADY_STARTED: Self = Self::error(20);
    /// `EFI_WARN_UNKNOWN_GLYPH`, which is a warning.
    pub const WARN_UNKNOWN_GLYPH: Self = Self(1);
    /// `EFI_WARN_DELETE_FAILURE`, which is a warning.
    pub const WARN_DELETE_FAILURE: Self = Self(2);

    /// An error has the highest bit set.
    const fn error(number: u64) -> Self {
        Self(1 << 63 | number)
    }

    /// Whether it is an error, and not success or a warning.
    #[must_use]
    pub const fn is_error(self) -> bool {
        self.0 >> 63 == 1
    }

    /// Success as `Ok`, and anything else as `Err`.
    ///
    /// # Errors
    ///
    /// The status itself.
    pub const fn done(self) -> Result<(), Self> {
        match self {
            Self::SUCCESS => Ok(()),
            other => Err(other),
        }
    }
}

impl From<Result<(), Self>> for Status {
    fn from(result: Result<(), Self>) -> Self {
        result.err().unwrap_or(Self::SUCCESS)
    }
}

/// An `EFI_GUID`, as the bytes that memory holds.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Guid(pub [u8; 16]);

impl Guid {
    /// The GUID that the specification writes as `{a, b, c, {d...}}`.
    #[must_use]
    pub const fn new(a: u32, b: u16, c: u16, d: [u8; 8]) -> Self {
        let ([a0, a1, a2, a3], [b0, b1], [c0, c1]) =
            (a.to_le_bytes(), b.to_le_bytes(), c.to_le_bytes());
        let [d0, d1, d2, d3, d4, d5, d6, d7] = d;
        Self([
            a0, a1, a2, a3, b0, b1, c0, c1, d0, d1, d2, d3, d4, d5, d6, d7,
        ])
    }

    /// Its two halves, as little-endian numbers.
    #[must_use]
    pub const fn halves(self) -> (u64, u64) {
        let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = self.0;
        (
            u64::from_le_bytes([a, b, c, d, e, f, g, h]),
            u64::from_le_bytes([i, j, k, l, m, n, o, p]),
        )
    }
}

/// `EVT_TIMER`: the event can be given a timer.
pub const EVENT_TIMER: u32 = 0x8000_0000;
/// `EVT_NOTIFY_WAIT`: its function is called while somebody waits for it.
pub const EVENT_NOTIFY_WAIT: u32 = 0x100;
/// `EVT_NOTIFY_SIGNAL`: its function is called when it is signaled.
pub const EVENT_NOTIFY_SIGNAL: u32 = 0x200;
/// `EVT_SIGNAL_EXIT_BOOT_SERVICES`.
pub const EVENT_EXIT_BOOT_SERVICES: u32 = 0x201;
/// `EVT_SIGNAL_VIRTUAL_ADDRESS_CHANGE`.
pub const EVENT_VIRTUAL_ADDRESS_CHANGE: u32 = 0x6000_0202;

/// The groups of events that the firmware signals (section 7.1).
pub mod groups {
    use super::Guid;

    /// `EFI_EVENT_GROUP_EXIT_BOOT_SERVICES`.
    pub const EXIT_BOOT_SERVICES: Guid = Guid::new(
        0x27ab_f055,
        0xb1b8,
        0x4c26,
        [0x80, 0x48, 0x74, 0x8f, 0x37, 0xba, 0xa2, 0xdf],
    );
    /// `EFI_EVENT_GROUP_BEFORE_EXIT_BOOT_SERVICES`.
    pub const BEFORE_EXIT_BOOT_SERVICES: Guid = Guid::new(
        0x8be0_e274,
        0x3970,
        0x4b44,
        [0x80, 0xc5, 0x1a, 0xb9, 0x50, 0x2f, 0x3b, 0xfc],
    );
    /// `EFI_EVENT_GROUP_VIRTUAL_ADDRESS_CHANGE`.
    pub const VIRTUAL_ADDRESS_CHANGE: Guid = Guid::new(
        0x13fa_7698,
        0xc831,
        0x49c7,
        [0x87, 0xea, 0x8f, 0x43, 0xfc, 0xc2, 0x51, 0x96],
    );
    /// `EFI_EVENT_GROUP_MEMORY_MAP_CHANGE`.
    pub const MEMORY_MAP_CHANGE: Guid = Guid::new(
        0x78be_e926,
        0x692f,
        0x48fd,
        [0x9e, 0xdb, 0x01, 0x42, 0x2e, 0xf0, 0xd7, 0xab],
    );
    /// `EFI_EVENT_GROUP_RESET_SYSTEM`.
    pub const RESET_SYSTEM: Guid = Guid::new(
        0x62da_6a56,
        0x13fb,
        0x485a,
        [0xa8, 0xda, 0xa3, 0xdd, 0x79, 0x12, 0xcb, 0x6b],
    );
    /// `EFI_HII_SET_KEYBOARD_LAYOUT_EVENT_GUID`.
    pub const KEYBOARD_LAYOUT: Guid = Guid::new(
        0x1498_2a4f,
        0xb0ed,
        0x45b8,
        [0xa8, 0x11, 0x5a, 0x7a, 0x9b, 0xc2, 0x32, 0xdf],
    );
}

/// The levels of `EFI_TPL`.
pub mod tpl {
    /// `TPL_APPLICATION`: the lowest, where programs run.
    pub const APPLICATION: u64 = 4;
    /// `TPL_CALLBACK`.
    pub const CALLBACK: u64 = 8;
    /// `TPL_NOTIFY`.
    pub const NOTIFY: u64 = 16;
    /// `TPL_HIGH_LEVEL`: interrupts are masked.
    pub const HIGH_LEVEL: u64 = 31;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_guid_has_mixed_byte_order() {
        // `EFI_DEVICE_PATH_PROTOCOL_GUID` as memory holds it.
        assert_eq!(
            protocols::DEVICE_PATH.0,
            [
                0x91, 0x6e, 0x57, 0x09, 0x3f, 0x6d, 0xd2, 0x11, 0x8e, 0x39, 0, 0xa0, 0xc9, 0x69,
                0x72, 0x3b
            ]
        );
    }

    #[test]
    fn errors_have_the_highest_bit() {
        assert_eq!(Status::ALREADY_STARTED.0, 0x8000_0000_0000_0014);
        assert!(Status::LOAD_ERROR.is_error() && !Status(5).is_error());
    }
}

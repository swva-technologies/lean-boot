// SPDX-License-Identifier: MIT
//! Every pointer that a program passes ends here.
//!
//! An address is used only if the page tables map all of the range as memory, and to write as
//! memory that can be written, and if it is not the firmware's own data. The stack is the
//! exception, because programs run on it. So a bad pointer gives a status and no fault. What
//! this cannot see is a wrong pointer to memory of the program itself.
//!
//! Interrupts are masked while anything is borrowed from here, so no function of the program
//! runs meanwhile.

#![allow(unsafe_code)]

use core::cell::RefCell;
use core::mem::MaybeUninit;
use core::ops::Range;
use core::ptr;

use lean_boot_mapping::{Need, PAGE, Tables};
use lean_boot_runtime::{Memory, Own};
use lean_boot_uefi::devices::KeyData;
use lean_boot_uefi::files::Time;
use lean_boot_uefi::protocols::{DriverBinding, LoadedImage};
use lean_boot_uefi::tables::{ConfigurationTable, SystemTable};
use lean_boot_uefi::{Guid, Status};

use lean_boot_runtime::lasting::Room;

/// Types for which any bytes are a value.
///
/// # Safety
///
/// They are.
pub(crate) unsafe trait Plain: Copy {}
// SAFETY: these are numbers, and structures of numbers.
unsafe impl Plain for u8 {}
// SAFETY: as above.
unsafe impl Plain for u16 {}
// SAFETY: as above.
unsafe impl Plain for u32 {}
// SAFETY: as above.
unsafe impl Plain for u64 {}
// SAFETY: as above.
unsafe impl Plain for Guid {}
// SAFETY: as above.
unsafe impl Plain for LoadedImage {}
// SAFETY: as above.
unsafe impl Plain for DriverBinding {}
// SAFETY: as above.
unsafe impl Plain for SystemTable {}
// SAFETY: as above.
unsafe impl Plain for ConfigurationTable {}
// SAFETY: as above.
unsafe impl Plain for KeyData {}
// SAFETY: as above.
unsafe impl Plain for Time {}

/// Types for which zeros are a value.
///
/// # Safety
///
/// They are.
pub(crate) unsafe trait Zeroed {}
// SAFETY: it has numbers, and functions that may be missing.
unsafe impl Zeroed for Own {}
// SAFETY: it has numbers.
unsafe impl Zeroed for Room {}

/// How many characters of a string are read at a time.
pub(crate) const PART: usize = 64;

/// The memory that programs may name.
pub(crate) struct Reach {
    /// The page tables that are on. Even a question changes their words, so they are borrowed
    /// for each one, and never longer.
    tables: RefCell<Tables<'static>>,
    /// The firmware's own data, without the stack.
    own: Range<u64>,
    /// What the runtime part keeps, and the memory for the disk with the variables, once there are any.
    kept: [Range<u64>; 2],
}

impl Reach {
    /// All that the tables map, but for the firmware's own data.
    pub(crate) const fn new(tables: Tables<'static>, own: Range<u64>) -> Self {
        Self {
            tables: RefCell::new(tables),
            own,
            kept: [0..0, 0..0],
        }
    }

    /// The page tables, to change them.
    pub(crate) fn tables(&mut self) -> &mut Tables<'static> {
        self.tables.get_mut()
    }

    /// Whether all of a range can be used in some way.
    fn usable(&self, at: u64, length: u64, need: Need) -> bool {
        let tables = self.tables.try_borrow_mut();
        tables.is_ok_and(|mut tables| tables.usable(at, length, need))
    }

    /// Whether a range can be read, or written.
    fn may(&self, at: u64, length: u64, need: Need) -> Result<(), Status> {
        let end = at.checked_add(length).ok_or(Status::INVALID_PARAMETER)?;
        let mut own = self.kept.iter().chain([&self.own]);
        let own = own.any(|r| at < r.end && r.start < end);
        if at != 0 && !own && self.usable(at, length, need) {
            Ok(())
        } else {
            Err(Status::INVALID_PARAMETER)
        }
    }

    /// Takes memory that was allocated for the firmware's own use. It is never given back, and no program can
    /// name it any more. This happens twice at most.
    pub(crate) fn keep<T: Zeroed>(&mut self, at: u64) -> Result<&'static mut T, Status> {
        let size = size_of::<T>() as u64;
        let free = self.kept.iter().position(|kept| kept.end == 0);
        let (Some(free), true) = (free, at.is_multiple_of(align_of::<T>() as u64)) else {
            return Err(Status::INVALID_PARAMETER);
        };
        self.bytes_mut(at, size)?.fill(0);
        let kept = self.kept.get_mut(free).ok_or(Status::OUT_OF_RESOURCES)?;
        *kept = at..at.saturating_add(size);
        // SAFETY: the memory can be written and is aligned, zeros are a `T`, and from here on
        // `may` refuses it, so this is the only reference while boot services run.
        Ok(unsafe { &mut *pointer(at) })
    }

    /// Whether there is code at an address.
    pub(crate) fn is_code(&self, at: u64) -> bool {
        at.is_multiple_of(4) && self.usable(at, 4, Need::Execute)
    }

    /// Reads a value, which need not be aligned.
    pub(crate) fn load<T: Plain>(&self, at: u64) -> Result<T, Status> {
        self.may(at, size_of::<T>() as u64, Need::Read)?;
        let mut value = MaybeUninit::<T>::uninit();
        // SAFETY: the range is mapped and is not the firmware's data, any bytes are a `T`, and
        // all of its bytes are written.
        unsafe {
            let to = value.as_mut_ptr().cast::<u8>();
            ptr::copy_nonoverlapping(pointer(at), to, size_of::<T>());
            Ok(value.assume_init())
        }
    }

    /// Whether [`Self::store`] would work, for calls that must change nothing if it does not.
    pub(crate) fn can_store<T>(&self, at: u64) -> Result<(), Status> {
        self.may(at, size_of::<T>() as u64, Need::Write)
    }

    /// Writes a value, to a place that need not be aligned.
    pub(crate) fn store<T: Copy>(&mut self, at: u64, value: T) -> Result<(), Status> {
        self.can_store::<T>(at)?;
        // SAFETY: the range can be written and is not the firmware's data, and nothing is
        // borrowed from `self`.
        unsafe { pointer::<T>(at).write_unaligned(value) };
        Ok(())
    }

    /// Some bytes, to read.
    pub(crate) fn bytes(&self, at: u64, length: u64) -> Result<&[u8], Status> {
        self.may(at, length, Need::Read)?;
        let length = usize::try_from(length).map_err(|_| Status::INVALID_PARAMETER)?;
        // SAFETY: the range is mapped and is not the firmware's data. Whatever writes to it
        // needs `self` to itself, or an interrupt.
        Ok(unsafe { core::slice::from_raw_parts(pointer(at), length) })
    }

    /// The next characters of a string of UCS-2, up to [`PART`] of them, and how many there are.
    /// A 0 ends the string. They are the last ones if there are fewer than that before a page
    /// ends, and the caller goes on after them if none was 0.
    pub(crate) fn text(&self, at: u64) -> Result<([u16; PART], usize), Status> {
        let mut part = [0; PART];
        // What follows the string may not be mapped, so one look stays inside a page.
        let left = PAGE.wrapping_sub(at & PAGE.wrapping_sub(1)) >> 1;
        if left == 0 {
            // One character lies across two pages.
            if let Some(first) = part.first_mut() {
                *first = self.load(at)?;
            }
            return Ok((part, 1));
        }
        let bytes = self.bytes(at, left.min(PART as u64) << 1)?;
        let (pairs, _) = bytes.as_chunks();
        for (to, pair) in part.iter_mut().zip(pairs) {
            *to = u16::from_le_bytes(*pair);
        }
        Ok((part, pairs.len().min(PART)))
    }

    /// Some bytes, to write.
    pub(crate) fn bytes_mut(&mut self, at: u64, length: u64) -> Result<&mut [u8], Status> {
        self.may(at, length, Need::Write)?;
        let length = usize::try_from(length).map_err(|_| Status::INVALID_PARAMETER)?;
        // SAFETY: the range can be written and is not the firmware's data. It is borrowed with
        // `self`, so nothing else is.
        Ok(unsafe { core::slice::from_raw_parts_mut(pointer(at), length) })
    }

    /// Copies bytes between two ranges, which may overlap.
    pub(crate) fn copy(&mut self, from: u64, to: u64, length: u64) -> Result<(), Status> {
        self.may(from, length, Need::Read)?;
        self.may(to, length, Need::Write)?;
        let length = usize::try_from(length).map_err(|_| Status::INVALID_PARAMETER)?;
        // SAFETY: both ranges are mapped, the second can be written, neither is the firmware's
        // data, and nothing is borrowed from `self`.
        unsafe { ptr::copy(pointer::<u8>(from), pointer::<u8>(to), length) };
        Ok(())
    }

    /// The loader's copies: reads `file`, and writes to memory that was just allocated for a
    /// program. The two must not overlap; a write that would is refused.
    pub(crate) fn split(
        &mut self,
        file: Range<u64>,
        program: Range<u64>,
    ) -> Result<(&[u8], &mut [u8]), Status> {
        let lengths = [&file, &program].map(|r| r.end.saturating_sub(r.start));
        let [file_length, length] = lengths;
        self.may(file.start, file_length, Need::Read)?;
        self.may(program.start, length, Need::Write)?;
        if file.start < program.end && program.start < file.end {
            return Err(Status::INVALID_PARAMETER);
        }
        let size = |length| usize::try_from(length).map_err(|_| Status::INVALID_PARAMETER);
        let (file_size, size) = (size(file_length)?, size(length)?);
        // SAFETY: both ranges are mapped, the second can be written, neither is the firmware's
        // data, they do not overlap, and both are borrowed with `self`.
        unsafe {
            Ok((
                core::slice::from_raw_parts(pointer(file.start), file_size),
                core::slice::from_raw_parts_mut(pointer(program.start), size),
            ))
        }
    }
}

impl Memory for Reach {
    fn bytes(&self, at: u64, length: u64) -> Result<&[u8], Status> {
        Self::bytes(self, at, length)
    }
    fn bytes_mut(&mut self, at: u64, length: u64) -> Result<&mut [u8], Status> {
        Self::bytes_mut(self, at, length)
    }
}

/// The pointer to an address that a program gave as a number.
fn pointer<T>(at: u64) -> *mut T {
    ptr::with_exposed_provenance_mut(usize::try_from(at).unwrap_or(0))
}

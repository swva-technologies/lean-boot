// SPDX-License-Identifier: MIT
//! The table of handles written directly in Rust. It exists only to be compared with the
//! proved one, in answers and in instructions; nothing else may use it.

use lean_boot_handles::{Entry, Protocol, Refusal};

use crate::handles::{Calls, Handles, Space, replayed};

/// The table.
pub(crate) struct Rows<'s, const N: usize> {
    rows: &'s mut [Entry; N],
    count: usize,
    next: u64,
}

impl<const N: usize> Rows<'_, N> {
    fn rows(&self) -> &[Entry] {
        self.rows.get(..self.count).unwrap_or_default()
    }

    /// Puts a row at the end, if there is room.
    fn push(&mut self, row: Entry) -> Result<(), Refusal> {
        *self.rows.get_mut(self.count).ok_or(Refusal::Full)? = row;
        self.count = self.count.saturating_add(1);
        Ok(())
    }

    /// Where a row is, or what is wrong with asking for it.
    fn place(&self, handle: u64, test: impl Fn(&Entry) -> bool) -> Result<usize, Refusal> {
        self.rows()
            .iter()
            .position(test)
            .ok_or_else(|| self.lacks(handle))
    }

    fn lacks(&self, handle: u64) -> Refusal {
        if self.rows().iter().any(|row| row.handle == handle) {
            Refusal::Missing
        } else {
            Refusal::Unknown
        }
    }

    fn create(&mut self, protocol: Protocol, interface: u64) -> Result<u64, Refusal> {
        let handle = self.next;
        let next = handle.checked_add(1).ok_or(Refusal::Full)?;
        self.push(Entry {
            handle,
            protocol,
            interface,
        })?;
        self.next = next;
        Ok(handle)
    }

    fn install(&mut self, handle: u64, id: Protocol, interface: u64) -> Result<(), Refusal> {
        match self.find(handle, id) {
            Ok(_) => Err(Refusal::Taken),
            Err(Refusal::Missing) => self.push(Entry {
                handle,
                protocol: id,
                interface,
            }),
            Err(refusal) => Err(refusal),
        }
    }

    fn uninstall(&mut self, handle: u64, id: Protocol, interface: u64) -> Result<(), Refusal> {
        let row = Entry {
            handle,
            protocol: id,
            interface,
        };
        let at = self.place(handle, |r| *r == row)?;
        self.rows.copy_within(at.saturating_add(1)..self.count, at);
        self.count = self.count.saturating_sub(1);
        Ok(())
    }

    fn replace(&mut self, handle: u64, id: Protocol, old: u64, new: u64) -> Result<(), Refusal> {
        let row = Entry {
            handle,
            protocol: id,
            interface: old,
        };
        let at = self.place(handle, |r| *r == row)?;
        if let Some(row) = self.rows.get_mut(at) {
            row.interface = new;
        }
        Ok(())
    }

    fn find(&self, handle: u64, id: Protocol) -> Result<u64, Refusal> {
        let mut rows = self.rows().iter();
        rows.find(|r| r.handle == handle && r.protocol == id)
            .map(|r| r.interface)
            .ok_or_else(|| self.lacks(handle))
    }

    fn entries(&self) -> impl Iterator<Item = Entry> {
        self.rows().iter().copied()
    }
}

/// The table written in Rust.
pub(crate) struct Written;

impl Handles for Written {
    type Table<'s, const W: usize, const N: usize> = Rows<'s, N>;
    fn start<const W: usize, const N: usize>(space: &mut Space) -> Option<Rows<'_, N>> {
        Some(Rows {
            rows: space.rows.first_chunk_mut()?,
            count: 0,
            next: 1,
        })
    }
}

replayed!(Rows);

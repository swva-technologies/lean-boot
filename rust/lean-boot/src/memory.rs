// SPDX-License-Identifier: MIT
//! The memory services: the map a guest starts with, and UEFI's calls on it.
//!
//! What each call does is decided by the proved cores behind [`Memory`]. Here are
//! UEFI's status numbers and the layout of what `GetMemoryMap` writes.

use core::fmt::{self, Write};
use core::ops::Range;

use lean_boot_blocks::{HeapWords, Memory};
use lean_boot_mapping::{Firmware, PAGE};
use lean_boot_memory::{ENTRIES, Entry, Kind, Map, Place, Refusal, Start};
use lean_boot_tree::{Findings, Kind as Found};
use lean_boot_uefi::Status;

use crate::plan::Problem;

/// The words the firmware keeps for the map.
pub const WORDS: usize = lean_boot_memory::words(ENTRIES);

/// Builds the map a guest starts with. All its RAM is free but for what the firmware takes:
/// what nobody may map, the firmware itself, the device tree, and what the tree reserves.
/// Where two of these overlap, the first keeps its kind. The range of whole pages `apart`, if there is
/// one, stays free, though the tree reserves it: the caller allocates it at once.
///
/// # Errors
///
/// Ranges of RAM overlap, or the map has too few entries.
pub fn set_up<'w>(
    words: &'w mut [u64; WORDS],
    findings: &Findings<'_>,
    tree: &Range<u64>,
    image: &Firmware,
    apart: Option<(u64, u64)>,
) -> Result<Map<'w, WORDS>, Problem> {
    let mut start = Start::new(words);
    for ram in findings.of(Found::Memory) {
        start = start.add(ram.start, ram.length).map_err(Problem::Memory)?;
    }
    let own = [
        (&(image.code..image.constants), Kind::BOOT_CODE),
        (&image.whole(), Kind::BOOT_DATA),
        (tree, Kind::BOOT_DATA),
    ];
    let own = own.map(|(r, kind)| (r.start, r.end.saturating_sub(r.start), kind));
    let hidden = findings.of(Found::Unmapped);
    let hidden = hidden.map(|f| (f.start, f.length, Kind::RESERVED));
    let kept = findings
        .iter()
        .filter(|f| matches!(f.kind, Found::Reserved | Found::Pool));
    // What is before that range, and after it, in each that has all of it.
    let kept = kept.flat_map(|f| {
        let (start, end) = (f.start, f.start.saturating_add(f.length));
        let (from, to) = apart
            .map(|(at, length)| (at, at.saturating_add(length)))
            .filter(|&(from, to)| start <= from && to <= end)
            .unwrap_or((end, end));
        [(start, from), (to, end)]
    });
    let kept = kept.map(|(start, end)| (start, end.saturating_sub(start), Kind::BOOT_DATA));
    let kept = kept.filter(|&(_, length, _)| length != 0);
    for (first, length, kind) in hidden.chain(own).chain(kept) {
        start = start.take(first, length, kind).map_err(Problem::Memory)?;
    }
    Ok(start.done())
}

/// Prints the map.
///
/// # Errors
///
/// Those of `out`.
pub fn describe<const W: usize>(map: &mut Map<'_, W>, out: &mut impl Write) -> fmt::Result {
    writeln!(out, "memory map, {} entries", map.count())?;
    for Entry {
        kind, start, pages, ..
    } in map.entries()
    {
        writeln!(out, "  {start:#x} {pages} pages, {kind}")?;
    }
    Ok(())
}

/// UEFI's status for a refusal.
const fn status(refusal: Refusal) -> Status {
    match refusal {
        Refusal::InvalidParameter => Status::INVALID_PARAMETER,
        Refusal::OutOfResources => Status::OUT_OF_RESOURCES,
        Refusal::NotFound => Status::NOT_FOUND,
        // A program may not call a boot service then, and UEFI names no status for it.
        Refusal::Ended => Status::UNSUPPORTED,
    }
}

/// The bytes of an `EFI_MEMORY_DESCRIPTOR`, version 1.
pub const DESCRIPTOR: usize = 40;

/// `EFI_MEMORY_RUNTIME`.
const RUNTIME: u64 = 1 << 63;
/// `EFI_MEMORY_UC`.
const UNCACHED: u64 = 1;

/// What `GetMemoryMap` tells besides the map.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MapInfo {
    /// The bytes of the whole map, whether or not they were written.
    pub size: usize,
    /// The map key.
    pub key: u64,
    /// The bytes from one descriptor to the next.
    pub descriptor: usize,
    /// The version of the descriptors.
    pub version: u32,
}

/// UEFI's memory services.
#[derive(Debug)]
pub struct Services<'w, const W: usize> {
    memory: Memory<'w, W>,
    /// The most entries the map has had.
    most: u64,
    /// The first address and the pages of the registers that the runtime part uses, if it uses some.
    registers: Option<(u64, u64)>,
}

impl<'w, const W: usize> Services<'w, W> {
    /// The services on this map. What the words for the heaps hold does not matter.
    #[must_use]
    pub fn new(map: Map<'w, W>, heaps: &'w mut HeapWords) -> Self {
        let most = map.count();
        let memory = Memory::new(map, heaps);
        Self {
            memory,
            most,
            registers: None,
        }
    }

    /// The most entries the map has had, which says how close it came to being full.
    #[must_use]
    pub const fn most(&self) -> u64 {
        self.most
    }

    /// How many regions the small blocks of the pool have taken.
    #[must_use]
    pub fn regions(&self) -> usize {
        self.memory.regions()
    }

    /// Notes how many entries a call has left, and gives its answer in UEFI's words.
    fn done<T>(&mut self, answer: Result<T, Refusal>) -> Result<T, Status> {
        self.most = self.most.max(self.memory.count());
        answer.map_err(status)
    }

    /// `AllocatePages`. Answers with an address.
    ///
    /// # Errors
    ///
    /// UEFI's status.
    pub fn allocate_pages(&mut self, place: Place, kind: Kind, count: u64) -> Result<u64, Status> {
        let answer = self.memory.allocate_pages(kind, place, count);
        self.done(answer)
    }

    /// Allocates pages that start at a multiple of `align` pages. Answers with an address.
    ///
    /// # Errors
    ///
    /// UEFI's status.
    pub fn allocate_aligned(&mut self, kind: Kind, count: u64, align: u64) -> Result<u64, Status> {
        const FULL: Status = Status::OUT_OF_RESOURCES;
        let align = align.max(1);
        // Enough for such a start to be in it, and then the rest goes back.
        let more = align.saturating_sub(1);
        let all = count.checked_add(more).ok_or(FULL)?;
        let step = align.checked_mul(PAGE).ok_or(FULL)?;
        let first = self.allocate_pages(Place::ANY, kind, all)?;
        let start = first.checked_next_multiple_of(step).ok_or(FULL)?;
        let before = start.saturating_sub(first).div_ceil(PAGE);
        let end = start.saturating_add(count.saturating_mul(PAGE));
        for (from, pages) in [(first, before), (end, more.saturating_sub(before))] {
            if pages == 0 {
                continue;
            }
            if let Err(status) = self.free_pages(from, pages) {
                // The map has no room for one more entry. All that is left goes back.
                let left = if from == first { first } else { start };
                let gone = left.saturating_sub(first).div_ceil(PAGE);
                let _ = self.free_pages(left, all.saturating_sub(gone));
                return Err(status);
            }
        }
        Ok(start)
    }

    /// `FreePages`.
    ///
    /// # Errors
    ///
    /// UEFI's status.
    pub fn free_pages(&mut self, address: u64, count: u64) -> Result<(), Status> {
        let answer = self.memory.free_pages(address, count);
        self.done(answer)
    }

    /// `AllocatePool`. Answers with an address.
    ///
    /// # Errors
    ///
    /// UEFI's status.
    pub fn allocate_pool(&mut self, kind: Kind, bytes: u64) -> Result<u64, Status> {
        let answer = self.memory.allocate_pool(kind, bytes);
        self.done(answer)
    }

    /// `FreePool`.
    ///
    /// # Errors
    ///
    /// UEFI's status.
    pub fn free_pool(&mut self, address: u64) -> Result<(), Status> {
        let answer = self.memory.free_pool(address);
        self.done(answer)
    }

    /// Adds registers of a device to what `GetMemoryMap` tells, so that an operating system gives the
    /// runtime part addresses for them. They are no RAM, which is all that the map itself covers.
    pub const fn add_registers(&mut self, start: u64, pages: u64) {
        self.registers = Some((start, pages));
    }

    /// `GetMemoryMap`. Writes the map if the buffer holds it all, and otherwise nothing.
    pub fn get_memory_map(&mut self, buffer: &mut [u8]) -> (Status, MapInfo) {
        let count = usize::try_from(self.memory.count()).unwrap_or(usize::MAX);
        let count = count.saturating_add(self.registers.iter().len());
        let info = MapInfo {
            size: count.saturating_mul(DESCRIPTOR),
            key: self.memory.key(),
            descriptor: DESCRIPTOR,
            version: 1,
        };
        let Some(buffer) = buffer.get_mut(..info.size) else {
            return (Status::BUFFER_TOO_SMALL, info);
        };
        let (descriptors, _) = buffer.as_chunks_mut::<DESCRIPTOR>();
        let registers = self.registers.map(|(start, pages)| Entry {
            kind: Kind::REGISTERS,
            start,
            pages,
            attributes: RUNTIME | UNCACHED,
        });
        let entries = self.memory.entries().chain(registers);
        for (to, entry) in descriptors.iter_mut().zip(entries) {
            // The virtual address is 0 until an operating system gives one.
            let words = [
                u64::from(entry.kind.0),
                entry.start,
                0,
                entry.pages,
                entry.attributes,
            ];
            let (fields, _) = to.as_chunks_mut::<8>();
            for (field, word) in fields.iter_mut().zip(words) {
                *field = word.to_le_bytes();
            }
        }
        (Status::SUCCESS, info)
    }

    /// The map key.
    #[must_use]
    pub const fn key(&self) -> u64 {
        self.memory.key()
    }

    /// How many entries there are.
    #[must_use]
    pub const fn count(&self) -> u64 {
        self.memory.count()
    }

    /// One of them.
    pub fn entry(&mut self, i: u64) -> Option<Entry> {
        self.memory.entry(i)
    }

    /// The entry that holds an address.
    pub fn at(&mut self, address: u64) -> Option<Entry> {
        self.memory.entries().find(|entry| {
            let size = entry.pages.saturating_mul(PAGE);
            address.checked_sub(entry.start).is_some_and(|at| at < size)
        })
    }

    /// The memory side of `ExitBootServices`: ends boot services if the key is the map's.
    ///
    /// # Errors
    ///
    /// UEFI's status. The key is an old one, and nothing has changed.
    pub fn exit_boot_services(&mut self, key: u64) -> Result<(), Status> {
        self.memory.exit(key).map_err(status)
    }
}

#[cfg(test)]
#[allow(
    clippy::unwrap_used,
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::panic
)]
mod tests {
    extern crate std;
    use super::*;
    use std::vec::Vec;

    /// What the services remember with.
    type Room = ([u64; WORDS], std::boxed::Box<HeapWords>);

    /// Room for them, which may hold anything.
    fn room() -> Room {
        ([7; WORDS], std::boxed::Box::new([[7; _]; _]))
    }

    /// A guest with 1 MiB of RAM, of which the firmware has the first 64 KiB.
    fn services((words, heaps): &mut Room) -> Services<'_, WORDS> {
        let start = Start::new(words).add(0x4000_0000, 1 << 20).unwrap();
        let start = start.take(0x4000_0000, 1 << 16, Kind::BOOT_CODE).unwrap();
        Services::new(start.done(), heaps)
    }

    /// The map as its bytes say, by kind, address, pages and attributes.
    fn read(services: &mut Services<'_, WORDS>) -> (Vec<[u64; 4]>, MapInfo) {
        let mut buffer = std::vec![0xff; 40 * 1024];
        let (status, info) = services.get_memory_map(&mut buffer);
        assert_eq!(status, Status::SUCCESS);
        assert!(buffer.iter().skip(info.size).all(|&byte| byte == 0xff));
        let entries = buffer.chunks(info.descriptor).take(info.size / 40);
        let entries = entries.map(|bytes| {
            let (words, _) = bytes.as_chunks();
            let [kind, start, 0, pages, attributes] = words
                .iter()
                .map(|&w| u64::from_le_bytes(w))
                .collect::<Vec<_>>()[..]
            else {
                panic!("a virtual address");
            };
            [kind, start, pages, attributes]
        });
        (entries.collect(), info)
    }

    #[test]
    fn the_map_is_written_in_uefis_layout() {
        let mut room = room();
        let mut services = services(&mut room);
        let at = services.allocate_pages(Place::ANY, Kind::RUNTIME_DATA, 3);
        assert_eq!(at, Ok(0x400f_0000));
        let (entries, info) = read(&mut services);
        assert_eq!((info.size, info.descriptor, info.version), (120, 40, 1));
        assert_eq!(
            entries,
            [
                [3, 0x4000_0000, 16, 8],
                [7, 0x4001_0000, 224, 8],
                [6, 0x400f_0000, 16, 1 << 63 | 8]
            ]
        );
    }

    #[test]
    fn registers_come_last_and_change_nothing_else() {
        let mut room = room();
        let mut services = services(&mut room);
        let (before, old) = read(&mut services);
        services.add_registers(0x0a00_0000, 16);
        let (mut entries, info) = read(&mut services);
        assert_eq!((info.key, info.size), (old.key, old.size + 40));
        assert_eq!(entries.pop(), Some([11, 0x0a00_0000, 16, 1 << 63 | 1]));
        assert_eq!(entries, before);
        assert_eq!(services.exit_boot_services(info.key), Ok(()));
    }

    #[test]
    fn what_is_aligned_takes_no_more_than_it_needs() {
        let mut room = room();
        let mut services = services(&mut room);
        let data = Kind::LOADER_DATA;
        services.allocate_pages(Place::ANY, data, 1).unwrap();
        let free = |s: &mut Services<'_, WORDS>| -> u64 {
            let (entries, _) = read(s);
            entries.iter().filter(|e| e[0] == 7).map(|e| e[2]).sum()
        };
        let before = free(&mut services);
        for (count, align) in [(3, 16), (16, 16), (1, 0), (5, 1), (2, 3), (1, 64)] {
            let start = services.allocate_aligned(data, count, align).unwrap();
            assert_eq!(start % (align.max(1) * PAGE), 0);
            assert_eq!(free(&mut services), before - count);
            assert_eq!(services.free_pages(start, count), Ok(()));
            assert_eq!(free(&mut services), before);
        }
        for (count, align) in [(1, 257), (1, u64::MAX), (u64::MAX, 2)] {
            assert!(services.allocate_aligned(data, count, align).is_err());
            assert_eq!(free(&mut services), before);
        }
    }

    #[test]
    fn a_small_buffer_is_left_alone() {
        let mut room = room();
        let mut services = services(&mut room);
        let mut buffer = [0xff; 79];
        let (status, info) = services.get_memory_map(&mut buffer);
        assert_eq!((status, info.size), (Status::BUFFER_TOO_SMALL, 80));
        assert_eq!(buffer, [0xff; 79]);
    }

    #[test]
    fn a_stale_key_changes_nothing() {
        let mut room = room();
        let mut services = services(&mut room);
        let (_, old) = read(&mut services);
        let block = services.allocate_pool(Kind::LOADER_DATA, 100).unwrap();
        let before = read(&mut services);
        for key in [old.key, before.1.key + 1, u64::MAX] {
            let refused = services.exit_boot_services(key);
            assert_eq!(refused, Err(Status::INVALID_PARAMETER));
            assert_eq!(read(&mut services), before);
        }
        // Boot services go on.
        assert_eq!(services.free_pool(block), Ok(()));
        let (_, now) = read(&mut services);
        assert_eq!(services.exit_boot_services(now.key), Ok(()));
        let refused = services.allocate_pool(Kind::LOADER_DATA, 1);
        assert_eq!(refused, Err(Status::UNSUPPORTED));
    }

    #[test]
    fn a_full_map_refuses_a_free_that_splits_an_entry() {
        let mut room = room();
        let start = Start::new(&mut room.0).add(0x4000_0000, 1 << 30).unwrap();
        let mut s = Services::new(start.done(), &mut room.1);
        let data = Kind::LOADER_DATA;
        let first = s.allocate_pages(Place::ANY, data, 1).unwrap();
        s.allocate_pages(Place::ANY, data, 1).unwrap();
        let mut last = 0;
        while let Ok(block) = s.allocate_pool(data, 4097) {
            last = block;
        }
        let before = read(&mut s);
        assert_eq!(s.free_pages(first, 1), Err(Status::OUT_OF_RESOURCES));
        assert_eq!(read(&mut s), before);
        assert_eq!(s.free_pool(last), Ok(()));
        assert_eq!(s.free_pages(first, 1), Ok(()));
    }

    #[test]
    fn each_refusal_has_its_status() {
        let mut room = room();
        let mut s = services(&mut room);
        let data = Kind::LOADER_DATA;
        let unknown = Place {
            mode: 3,
            address: 0,
        };
        let too_much = s.allocate_pages(Place::ANY, data, 257);
        assert_eq!(too_much, Err(Status(0x8000_0000_0000_0009)));
        let own = s.allocate_pages(Place::exactly(0x4000_0000), data, 1);
        assert_eq!(own, Err(Status(0x8000_0000_0000_000e)));
        let no_mode = s.allocate_pages(unknown, data, 1);
        assert_eq!(no_mode, Err(Status(0x8000_0000_0000_0002)));
        assert_eq!(s.free_pages(0x4000_0000, 1), Err(Status::NOT_FOUND));
        assert_eq!(s.free_pool(0x4000_0000), Err(Status::INVALID_PARAMETER));
    }
}

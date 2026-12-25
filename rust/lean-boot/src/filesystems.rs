// SPDX-License-Identifier: MIT
//! What is on the disks: a handle for each partition, and the file systems that are found.

use core::fmt::Write;

use lean_boot::partitions::{self, ROOM, Source};
use lean_boot::volumes::{Blocks as _, Cache, Fat, Reader, Room};
use lean_boot_memory::Kind;
use lean_boot_names::Names;
use lean_boot_partition::{Partition, WORDS};
use lean_boot_uefi::devices::BLOCK_IO;
use lean_boot_uefi::files::{FILE_SYSTEM, FileSystem};
use lean_boot_uefi::{Address, Handle, Status};

use crate::block::{self, Drive, Part, Shown};
use crate::devices::{DISKS, Path, name, publish};
use crate::files::{self, Files};
use crate::pointers::Reach;
use crate::protocols::{install, protocol};
use crate::registers::Console;
use crate::state::State;

/// The most partitions of all disks together that get a handle.
const PARTITIONS: usize = 64;
/// The most file systems.
const SYSTEMS: usize = 16;

/// A file system.
pub(crate) struct System {
    /// The address of its protocol, by which a program names it.
    pub(crate) interface: Address,
    /// The place of its disk.
    pub(crate) disk: usize,
    /// How it is laid out.
    pub(crate) fat: Fat,
}

/// What the work with disks needs memory for. It is apart from [`Volumes`] because it is all zero at
/// first, which takes no place in the image file.
pub(crate) struct Buffers {
    /// The bytes of the cache.
    room: Room,
    /// Words for the reader of partition tables.
    partitions: [u64; WORDS],
}

impl Buffers {
    /// As they are at first.
    pub(crate) const EMPTY: Self = Self {
        room: Room::EMPTY,
        partitions: [0; WORDS],
    };
}

/// All that is known of partitions, file systems and files.
pub(crate) struct Volumes {
    /// The partitions.
    pub(crate) parts: [Option<Part>; PARTITIONS],
    /// The file systems.
    pub(crate) systems: [Option<System>; SYSTEMS],
    /// The files that are open.
    pub(crate) files: Files,
    /// The last entry of a directory that was looked at.
    pub(crate) names: Names,
    cache: Cache,
}

impl Volumes {
    /// None yet.
    pub(crate) const fn new() -> Self {
        Self {
            parts: [None; PARTITIONS],
            systems: [const { None }; SYSTEMS],
            files: Files::new(),
            names: Names::new(),
            cache: Cache::new(),
        }
    }

    /// Forgets what is known of the blocks of a disk, because it is written to.
    pub(crate) fn forget(&mut self, disk: usize) {
        self.cache.forget(disk);
        let systems = &self.systems;
        self.files.forget_places(|system| {
            let system = systems.get(system).and_then(Option::as_ref);
            system.is_some_and(|system| system.disk == disk)
        });
    }
}

/// What reading a file system takes, all of it parts of the firmware's state.
pub(crate) struct Reading<'s> {
    /// The memory of programs.
    pub(crate) reach: &'s mut Reach,
    /// How the volume is laid out.
    pub(crate) fat: &'s mut Fat,
    /// Its disk, and the cache.
    pub(crate) reader: Reader<'s, Drive<'s>>,
}

/// Reads something of the file system in this place.
pub(crate) fn read<T>(
    s: &mut State,
    system: usize,
    work: impl FnOnce(&mut Reading<'_>) -> Result<T, Status>,
) -> Result<T, Status> {
    let State {
        reach,
        events,
        clock,
        devices,
        volumes,
        buffers,
        ..
    } = s;
    let system = volumes.systems.get_mut(system).and_then(Option::as_mut);
    let system = system.ok_or(Status::INVALID_PARAMETER)?;
    let mut drive = Drive {
        events,
        clock,
        devices,
        place: system.disk,
    };
    work(&mut Reading {
        reach,
        fat: &mut system.fat,
        reader: Reader {
            disk: &mut drive,
            cache: &mut volumes.cache,
            room: &mut buffers.room,
            number: system.disk,
        },
    })
}

/// Looks at every disk. What cannot be read or used is left out, since whoever wrote the disk
/// must not keep the firmware from starting. The debug console says what was found.
pub(crate) fn start(s: &mut State) {
    let Ok(room) = s.memory.allocate_pool(Kind::BOOT_DATA, ROOM as u64) else {
        let _ = writeln!(Console, "no memory to look for partitions");
        return;
    };
    for place in 0..DISKS {
        if look(s, place, room) == Err(Status::OUT_OF_RESOURCES) {
            let _ = writeln!(Console, "no room for more partitions or file systems");
            break;
        }
    }
    let _ = s.memory.free_pool(room);
}

/// Looks at one disk, if there is one in this place.
fn look(s: &mut State, place: usize, space: Address) -> Result<(), Status> {
    let Some(disk) = s.devices.disks.get(place).and_then(Option::as_ref) else {
        return Ok(());
    };
    let (shown, handle, base) = (Shown::of(&disk.driver), disk.handle, disk.base);
    let State {
        reach,
        events,
        clock,
        devices,
        buffers,
        ..
    } = s;
    let mut drive = Drive {
        events,
        clock,
        devices,
        place,
    };
    let mut found = [None; PARTITIONS];
    let mut count: usize = 0;
    let space = reach.bytes_mut(space, ROOM as u64)?;
    let source = partitions::find(&mut drive, &mut buffers.partitions, space, |_, part| {
        if let Some(to) = found.get_mut(count) {
            *to = Some(part);
        }
        count = count.saturating_add(1);
    });
    let Some(source) = source else {
        // A disk can be a volume as a whole.
        return mount(s, place, handle, 0, shown.blocks);
    };
    let table = match source {
        Source::Primary => "a GUID partition table",
        Source::Mbr => "an MBR",
        Source::Backup => "a second GUID partition table, and the first is damaged",
    };
    let _ = writeln!(Console, "disk at {base:#x} has {table}");
    for part in found.iter().flatten() {
        let handle = show(s, place, &shown, base, source, part)?;
        mount(s, place, handle, part.first, part.blocks)?;
    }
    if count > PARTITIONS {
        return Err(Status::OUT_OF_RESOURCES);
    }
    Ok(())
}

/// The node of a partition in a device path, and the end of the path.
#[repr(C, packed)]
#[derive(Clone, Copy)]
struct HardDrive {
    header: [u8; 4],
    number: u32,
    first: u64,
    blocks: u64,
    signature: [u8; 16],
    /// 1 for an MBR and 2 for a GUID partition table.
    format: u8,
    /// 1 for the four bytes of an MBR, and 2 for a GUID.
    signature_type: u8,
    end: [u8; 4],
}
const _: () = assert!(size_of::<HardDrive>() == 46);

/// Gives a partition a handle.
fn show(
    s: &mut State,
    disk: usize,
    shown: &Shown,
    base: u64,
    source: Source,
    part: &Partition,
) -> Result<Handle, Status> {
    let (number, first, blocks) = (part.number, part.first, part.blocks);
    let _ = writeln!(Console, "  partition {number} at {first:#x} +{blocks:#x}");
    let free = s.volumes.parts.iter().position(Option::is_none);
    let free = free.ok_or(Status::OUT_OF_RESOURCES)?;
    let format = if source == Source::Mbr { 1 } else { 2 };
    let node = HardDrive {
        // A hard drive among the media, and the length.
        header: [4, 1, 42, 0],
        number,
        first,
        blocks,
        signature: part.signature,
        format,
        signature_type: format,
        end: lean_boot::paths::END_WHOLE,
    };
    let interface = block::make(s, shown, true, blocks)?;
    let handle = name(s, interface, BLOCK_IO, &Path::with(base, node))?;
    if let Some(place) = s.volumes.parts.get_mut(free) {
        *place = Some(Part {
            interface,
            disk,
            first,
            blocks,
        });
    }
    Ok(handle)
}

/// Gives a handle the protocol of a file system, if there is one in these blocks.
fn mount(
    s: &mut State,
    disk: usize,
    handle: Handle,
    first: u64,
    blocks: u64,
) -> Result<(), Status> {
    let State {
        events,
        clock,
        devices,
        volumes,
        buffers,
        ..
    } = s;
    let mut drive = Drive {
        events,
        clock,
        devices,
        place: disk,
    };
    if drive.blocks() == 0 {
        return Ok(());
    }
    let mut reader = Reader {
        disk: &mut drive,
        cache: &mut volumes.cache,
        room: &mut buffers.room,
        number: disk,
    };
    let Ok(Some(fat)) = Fat::open(&mut reader, first, blocks) else {
        return Ok(());
    };
    let free = volumes.systems.iter().position(Option::is_none);
    let free = free.ok_or(Status::OUT_OF_RESOURCES)?;
    let (bits, clusters) = (fat.volume().bits(), fat.volume().clusters());
    let interface = FileSystem {
        revision: FileSystem::REVISION,
        open_volume: files::open_volume,
    };
    let interface = publish(s, interface)?;
    if let Some(place) = s.volumes.systems.get_mut(free) {
        *place = Some(System {
            interface,
            disk,
            fat,
        });
    }
    install(s, Some(handle), protocol(FILE_SYSTEM), interface)?;
    let _ = writeln!(Console, "  FAT{bits} at {first:#x}, {clusters} clusters");
    Ok(())
}

// SPDX-License-Identifier: MIT
//! What is on the disks: a handle for each partition, and the file systems that are found.

use core::fmt::Write;

use lean_boot::partitions::{self, ROOM, Source};
use lean_boot::volumes::{Blocks as _, Cache, Fat, Reader, Room};
use lean_boot_handles::Protocol;
use lean_boot_memory::Kind;
use lean_boot_names::Names;
use lean_boot_partition::{Partition, WORDS};
use lean_boot_uefi::devices::BLOCK_IO;
use lean_boot_uefi::files::{FILE_SYSTEM, FileSystem};
use lean_boot_uefi::protocols::DEVICE_PATH;
use lean_boot_uefi::{Address, Handle, Status, tpl};

use crate::block::{self, Drive, Part, Shown};
use crate::devices::{DISKS, Path, name, publish};
use crate::files::{self, Files};
use crate::pointers::Reach;
use crate::protocols::{install, protocol, uninstall};
use crate::registers::Console;
use crate::services::serve;
use crate::state::{State, with};

/// The most partitions of all disks together that get a handle.
pub(crate) const PARTITIONS: usize = 64;
/// The most file systems.
pub(crate) const SYSTEMS: usize = 16;

/// A file system.
pub(crate) struct System {
    /// The address of its protocol, by which a program names it.
    pub(crate) interface: Address,
    /// The handle that has it.
    pub(crate) handle: Handle,
    /// The place of its disk.
    pub(crate) disk: usize,
    /// How it is laid out.
    pub(crate) fat: Fat,
}

/// A partition that has a handle.
#[derive(Clone, Copy)]
pub(crate) struct Known {
    /// Where it is, for its protocol.
    pub(crate) part: Part,
    pub(crate) handle: Handle,
    /// The address of its device path.
    path: Address,
    /// The kind of its table, as [`Found::format`] has it.
    format: u8,
    /// What the table says.
    partition: Partition,
}

impl Known {
    /// Whether the node of a device path means this partition, by its contents. As in EDK II, the
    /// signature says which it is, with the number for an MBR, whose partitions share one.
    pub(crate) fn is_named(&self, node: &[u8]) -> bool {
        let number = node.first_chunk().map(|bytes| u32::from_le_bytes(*bytes));
        let signature = node.get(20..36) == Some(&self.partition.signature[..]);
        let sorts = node.get(36..38) == Some(&[self.format, self.format][..]);
        signature && sorts && (self.format == 2 || number == Some(self.partition.number))
    }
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
    pub(crate) parts: [Option<Known>; PARTITIONS],
    /// The file systems.
    pub(crate) systems: [Option<System>; SYSTEMS],
    /// The files that are open.
    pub(crate) files: Files,
    /// The last entry of a directory that was looked at.
    pub(crate) names: Names,
    cache: Cache,
    /// The disks that were written to since they were looked at.
    changed: [bool; DISKS],
    /// Whether they are being looked at again.
    looking: bool,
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
            changed: [false; DISKS],
            looking: false,
        }
    }

    /// Forgets what is known of the blocks of a disk, because it is written to, and has it looked at
    /// again.
    pub(crate) fn changed(&mut self, disk: usize) {
        self.mark(disk);
        self.cache.forget(disk);
        let systems = &self.systems;
        self.files.forget_places(|system| {
            let system = systems.get(system).and_then(Option::as_ref);
            system.is_some_and(|system| system.disk == disk)
        });
    }

    /// Has a disk looked at again.
    fn mark(&mut self, disk: usize) {
        if let Some(changed) = self.changed.get_mut(disk) {
            *changed = true;
        }
    }

    /// Drops a file system. Its files stay open.
    fn drop_system(&mut self, system: usize) {
        if let Some(place) = self.systems.get_mut(system) {
            *place = None;
        }
        self.files.lose(system);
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
    let system = system.ok_or(Status::MEDIA_CHANGED)?;
    let mut drive = Drive {
        events,
        clock,
        devices,
        place: system.disk,
        failed: false,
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

/// The partitions that a disk has by its own word.
struct Found {
    /// The table, or `None` if there is none that can be used.
    source: Option<Source>,
    parts: [Option<Partition>; PARTITIONS],
    /// How many the table has, those without room included.
    count: usize,
    /// Whether the disk failed on the way. A block that cannot be read counts as damaged.
    failed: bool,
}

impl Found {
    /// The number for the kind of table in a device path: 1 for an MBR and 2 for a GUID partition
    /// table, the second one too. 0 is none.
    const fn format(&self) -> u8 {
        match self.source {
            None => 0,
            Some(Source::Mbr) => 1,
            Some(Source::Primary | Source::Backup) => 2,
        }
    }

    /// Whether a partition that has a handle is still there, and still the same.
    fn has(&self, known: &Known) -> bool {
        known.format == self.format() && self.parts.contains(&Some(known.partition))
    }
}

/// A disk as programs know it.
#[derive(Clone, Copy)]
struct Whole {
    shown: Shown,
    handle: Handle,
    base: u64,
}

/// The disk in this place, if there is one.
fn whole(s: &State, place: usize) -> Option<Whole> {
    let disk = s.devices.disks.get(place)?.as_ref()?;
    Some(Whole {
        shown: Shown::of(&disk.driver),
        handle: disk.handle,
        base: disk.base,
    })
}

/// Looks at every disk. What cannot be read or used is left out, since whoever wrote the disk
/// must not keep the firmware from starting. The debug console says what was found.
pub(crate) fn start(s: &mut State) {
    for place in 0..DISKS {
        let done = find(s, place).and_then(|found| add(s, place, &found));
        if done == Err(Status::OUT_OF_RESOURCES) {
            let _ = writeln!(Console, "{NO_ROOM}");
            break;
        }
    }
}

/// What the debug console says if there are too many.
const NO_ROOM: &str = "no room for more partitions or file systems";

/// Looks again at the disks that programs have written to since they were looked at. Partitions and
/// file systems that are gone lose their protocols, and new ones get them. Those that are the same
/// keep their handles, and whoever uses one that goes is asked to let go of it first. If a program
/// does not, it stays, and the next time this is tried again.
///
/// It calls programs, so the state must not be borrowed. They can call this in turn, which does
/// nothing, and so does a call at a level at which drivers may not be called.
pub(crate) fn look_again() {
    let begins = with(|s| {
        let some = s.volumes.changed.contains(&true);
        let begins = some && !s.volumes.looking && !s.ended && s.events.tpl() <= tpl::CALLBACK;
        s.volumes.looking |= begins;
        begins
    });
    if !begins {
        return;
    }
    for place in 0..DISKS {
        let changed = with(|s| {
            let changed = s.volumes.changed.get_mut(place);
            changed.is_some_and(core::mem::take)
        });
        if changed && refresh(place).is_err() {
            with(|s| s.volumes.mark(place));
        }
    }
    // Drivers that are told of the new handles may look for what was found.
    let _ = serve(|s| {
        s.volumes.looking = false;
        Ok(())
    });
}

/// Looks again at one disk.
fn refresh(place: usize) -> Result<(), Status> {
    let found = with(|s| find(s, place))?;
    if found.failed {
        // Nothing goes only because the disk does not answer now.
        return Err(Status::DEVICE_ERROR);
    }
    let mut done = Ok(());
    for i in 0..PARTITIONS {
        let known = with(|s| s.volumes.parts.get(i).copied().flatten());
        if let Some(known) = known.filter(|k| k.part.disk == place && !found.has(k)) {
            done = done.and(remove(i, &known));
        }
    }
    for i in 0..SYSTEMS {
        let gone = with(|s| is_gone(s, place, i, &found))?;
        if let Some((handle, interface)) = gone {
            done = done.and(unmount(i, handle, interface));
        }
    }
    with(|s| add(s, place, &found)).inspect_err(|status| {
        if *status == Status::OUT_OF_RESOURCES {
            let _ = writeln!(Console, "{NO_ROOM}");
        }
    })?;
    done
}

/// Takes a partition from the programs, with the file system on it.
fn remove(i: usize, known: &Known) -> Result<(), Status> {
    let Known {
        part, handle, path, ..
    } = *known;
    let system = with(|s| {
        let mut systems = (0..).zip(&s.volumes.systems);
        systems.find_map(|(i, system)| {
            let system = system.as_ref().filter(|system| system.handle == handle)?;
            Some((i, system.interface))
        })
    });
    let own = [
        (protocol(BLOCK_IO), part.interface),
        (protocol(DEVICE_PATH), path),
    ];
    let [block, path] = own;
    let mut all = [block, block, path];
    let pairs = if let Some((_, interface)) = system {
        all[0] = (protocol(FILE_SYSTEM), interface);
        all.as_slice()
    } else {
        &own
    };
    // All of them, or none.
    withdraw(handle, pairs)?;
    with(|s| {
        if let Some((system, _)) = system {
            s.volumes.drop_system(system);
        }
        if let Some(place) = s.volumes.parts.get_mut(i) {
            *place = None;
        }
    });
    let _ = writeln!(Console, "  partition at {:#x} is gone", part.first);
    Ok(())
}

/// Takes a file system from the programs.
fn unmount(i: usize, handle: Handle, interface: Address) -> Result<(), Status> {
    withdraw(handle, &[(protocol(FILE_SYSTEM), interface)])?;
    with(|s| s.volumes.drop_system(i));
    Ok(())
}

/// Takes protocols from a handle and gives their memory back.
///
/// # Errors
///
/// Somebody uses one and does not let go of it.
fn withdraw(handle: Handle, pairs: &[(Protocol, Address)]) -> Result<(), Status> {
    match uninstall(handle, pairs) {
        Ok(()) => with(|s| {
            for &(_, interface) in pairs {
                let _ = s.memory.free_pool(interface);
            }
            Ok(())
        }),
        Err(Status::ACCESS_DENIED) => Err(Status::ACCESS_DENIED),
        // A program has taken one away itself. What is left there does nothing any more.
        Err(_) => Ok(()),
    }
}

/// Whether a file system is on this disk and is no longer what it was. Then its handle and its
/// protocol are given.
fn is_gone(
    s: &mut State,
    place: usize,
    i: usize,
    found: &Found,
) -> Result<Option<(Handle, Address)>, Status> {
    let system = s.volumes.systems.get(i).and_then(Option::as_ref);
    let Some(system) = system.filter(|system| system.disk == place) else {
        return Ok(None);
    };
    let (handle, interface, first) = (system.handle, system.interface, system.fat.first());
    let part = s
        .volumes
        .parts
        .iter()
        .flatten()
        .find(|k| k.handle == handle);
    let blocks = match part {
        Some(known) => known.part.blocks,
        // It is on the disk as a whole, where a table leaves no place for it.
        None if found.source.is_some() => return Ok(Some((handle, interface))),
        None => whole(s, place).map_or(0, |disk| disk.shown.blocks),
    };
    let now = open(s, place, first, blocks)?;
    let system = s.volumes.systems.get(i).and_then(Option::as_ref);
    let same = system
        .zip(now)
        .is_some_and(|(old, now)| old.fat.volume().is_like(now.volume()));
    Ok((!same).then_some((handle, interface)))
}

/// Finds the partitions of a disk.
///
/// # Errors
///
/// There is no memory for the work.
fn find(s: &mut State, place: usize) -> Result<Found, Status> {
    let mut found = Found {
        source: None,
        parts: [None; PARTITIONS],
        count: 0,
        failed: false,
    };
    if whole(s, place).is_none() {
        return Ok(found);
    }
    let space = s.memory.allocate_pool(Kind::BOOT_DATA, ROOM as u64)?;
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
        failed: false,
    };
    let done = reach.bytes_mut(space, ROOM as u64).map(|space| {
        partitions::find(&mut drive, &mut buffers.partitions, space, |_, part| {
            if let Some(to) = found.parts.get_mut(found.count) {
                *to = Some(part);
            }
            found.count = found.count.saturating_add(1);
        })
    });
    found.failed = drive.failed;
    let _ = s.memory.free_pool(space);
    found.source = done?;
    Ok(found)
}

/// Gives the partitions and file systems of a disk their protocols, but for those that have them.
///
/// # Errors
///
/// There is no room, or the disk failed for a file system. Then the others still have theirs.
fn add(s: &mut State, place: usize, found: &Found) -> Result<(), Status> {
    let Some(disk) = whole(s, place) else {
        return Ok(());
    };
    let Some(source) = found.source else {
        // A disk can be a volume as a whole.
        return mount(s, place, disk.handle, 0, disk.shown.blocks);
    };
    let table = match source {
        Source::Primary => "a GUID partition table",
        Source::Mbr => "an MBR",
        Source::Backup => "a second GUID partition table, and the first is damaged",
    };
    let mut said = false;
    let mut done = Ok(());
    for part in found.parts.iter().flatten() {
        let mut known = s.volumes.parts.iter().flatten();
        let known = known
            .find(|k| k.part.disk == place && k.format == found.format() && k.partition == *part);
        let handle = if let Some(known) = known {
            known.handle
        } else {
            if !said {
                let _ = writeln!(Console, "disk at {:#x} has {table}", disk.base);
                said = true;
            }
            show(s, place, &disk, found.format(), part)?
        };
        match mount(s, place, handle, part.first, part.blocks) {
            Err(Status::DEVICE_ERROR) => done = Err(Status::DEVICE_ERROR),
            other => other?,
        }
    }
    if found.count > PARTITIONS {
        return Err(Status::OUT_OF_RESOURCES);
    }
    done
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
    whole: &Whole,
    format: u8,
    part: &Partition,
) -> Result<Handle, Status> {
    let (number, first, blocks) = (part.number, part.first, part.blocks);
    let _ = writeln!(Console, "  partition {number} at {first:#x} +{blocks:#x}");
    let free = s.volumes.parts.iter().position(Option::is_none);
    let free = free.ok_or(Status::OUT_OF_RESOURCES)?;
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
    let interface = block::make(s, &whole.shown, true, blocks)?;
    let named = name(s, interface, BLOCK_IO, &Path::with(whole.base, node));
    let handle = named.inspect_err(|_| {
        let _ = s.memory.free_pool(interface);
    })?;
    let path = s.handles.find(handle, protocol(DEVICE_PATH)).unwrap_or(0);
    if let Some(place) = s.volumes.parts.get_mut(free) {
        *place = Some(Known {
            part: Part {
                interface,
                disk,
                first,
                blocks,
            },
            handle,
            path,
            format,
            partition: *part,
        });
    }
    Ok(handle)
}

/// Reads the first block of a volume. `None` if there is no FAT volume in these blocks.
///
/// # Errors
///
/// The disk has failed.
fn open(s: &mut State, disk: usize, first: u64, blocks: u64) -> Result<Option<Fat>, Status> {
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
        failed: false,
    };
    if drive.blocks() == 0 {
        return Ok(None);
    }
    let mut reader = Reader {
        disk: &mut drive,
        cache: &mut volumes.cache,
        room: &mut buffers.room,
        number: disk,
    };
    Fat::open(&mut reader, first, blocks).map_err(|_| Status::DEVICE_ERROR)
}

/// Gives a handle the protocol of a file system, if there is one in these blocks and the handle does
/// not have it yet.
fn mount(
    s: &mut State,
    disk: usize,
    handle: Handle,
    first: u64,
    blocks: u64,
) -> Result<(), Status> {
    let mut known = s.volumes.systems.iter().flatten();
    if known.any(|system| system.handle == handle) {
        return Ok(());
    }
    let Some(fat) = open(s, disk, first, blocks)? else {
        return Ok(());
    };
    let free = s.volumes.systems.iter().position(Option::is_none);
    let free = free.ok_or(Status::OUT_OF_RESOURCES)?;
    let (bits, clusters) = (fat.volume().bits(), fat.volume().clusters());
    let interface = FileSystem {
        revision: FileSystem::REVISION,
        open_volume: files::open_volume,
    };
    let interface = publish(s, interface)?;
    install(s, Some(handle), protocol(FILE_SYSTEM), interface).inspect_err(|_| {
        let _ = s.memory.free_pool(interface);
    })?;
    if let Some(place) = s.volumes.systems.get_mut(free) {
        *place = Some(System {
            interface,
            handle,
            disk,
            fat,
        });
    }
    let _ = writeln!(Console, "  FAT{bits} at {first:#x}, {clusters} clusters");
    Ok(())
}

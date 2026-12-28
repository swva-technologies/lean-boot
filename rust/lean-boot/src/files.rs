// SPDX-License-Identifier: MIT
//! `EFI_SIMPLE_FILE_SYSTEM_PROTOCOL` and `EFI_FILE_PROTOCOL` (UEFI 2.11, sections 13.4 and 13.5).
//! Files can only be read. Where UEFI leaves something open, this does what EDK II does with a
//! disk that cannot be written.

use lean_boot::paths::split;
use lean_boot::volumes::{Entry, LONGEST, Path, Problem, SEPARATOR, look_up};
use lean_boot_fat::Place;
use lean_boot_memory::Kind;
use lean_boot_names::Wanted;
use lean_boot_uefi::files::{
    FILE_INFO, FILE_SYSTEM, FILE_SYSTEM_INFO, File, FileInfo, FileSystemInfo, Time, VOLUME_LABEL,
};
use lean_boot_uefi::{Address, Guid, Status};

use crate::filesystems::{SYSTEMS, read};
use crate::pointers::{PART, Reach};
use crate::protocols::{LONGEST_PATH, locate_path, path_bytes, protocol};
use crate::services::serve;
use crate::state::State;

/// The most files and directories that are open at a time.
const FILES: usize = 64;
/// The place of a file system that is no longer there.
const GONE: usize = usize::MAX;
/// The bytes of a file's protocol.
const OWN: u64 = size_of::<File>() as u64;

/// What is read, and how far.
#[derive(Clone, Copy)]
enum Sort {
    File {
        cluster: u64,
        size: u64,
        position: u64,
        /// Where in its chain the last read ended.
        place: Option<Place>,
    },
    /// A copy of a directory, made when it was opened, and the slot to go on from.
    Directory { copy: Block, slot: u64 },
}

/// Memory of the firmware.
#[derive(Clone, Copy)]
struct Block {
    at: Address,
    size: u64,
}

/// A file or a directory that is open.
#[derive(Clone, Copy)]
struct Open {
    /// The address of its protocol, by which a program names it. Its `EFI_FILE_INFO` follows.
    interface: Address,
    /// The bytes of that.
    info: u64,
    /// The place of its file system, or [`GONE`].
    system: usize,
    path: Path,
    sort: Sort,
}

/// All files that are open.
pub(crate) struct Files {
    open: [Option<Open>; FILES],
}

impl Files {
    /// None yet.
    pub(crate) const fn new() -> Self {
        Self {
            open: [None; FILES],
        }
    }

    /// Forgets the places in the chains of files, for file systems of this kind.
    pub(crate) fn forget_places(&mut self, of: impl Fn(usize) -> bool) {
        for open in self.open.iter_mut().flatten() {
            if let Sort::File { place, .. } = &mut open.sort
                && of(open.system)
            {
                *place = None;
            }
        }
    }

    /// Leaves the files of a file system that goes without one. They can only be closed then.
    pub(crate) fn lose(&mut self, system: usize) {
        for open in self.open.iter_mut().flatten() {
            if open.system == system {
                open.system = GONE;
            }
        }
    }

    /// The file that has this protocol, if its file system is still there.
    fn live(&mut self, this: Address) -> Result<&mut Open, Status> {
        let open = self.get(this)?;
        if open.system == GONE {
            return Err(Status::MEDIA_CHANGED);
        }
        Ok(open)
    }

    /// The file that has this protocol.
    fn get(&mut self, this: Address) -> Result<&mut Open, Status> {
        let mut open = self.open.iter_mut().flatten();
        let found = open.find(|open| open.interface == this);
        found.ok_or(Status::INVALID_PARAMETER)
    }
}

/// The status for what could not be read.
const fn status(problem: Problem) -> Status {
    match problem {
        Problem::Disk => Status::DEVICE_ERROR,
        Problem::Corrupt => Status::VOLUME_CORRUPTED,
    }
}

/// Reads a directory into new memory.
fn copy(s: &mut State, system: usize, cluster: Option<u64>) -> Result<Block, Status> {
    let size = read(s, system, |r| {
        let size = r.fat.directory(&mut r.reader, cluster, None);
        Ok(size.map_err(status)? as u64)
    })?;
    let at = s.memory.allocate_pool(Kind::BOOT_DATA, size)?;
    let done = read(s, system, |r| {
        let to = r.reach.bytes_mut(at, size)?;
        // A disk that says something else now may give less. Zeros end a directory.
        to.fill(0);
        let done = r.fat.directory(&mut r.reader, cluster, Some(to));
        done.map_err(status)
    });
    if let Err(status) = done {
        let _ = s.memory.free_pool(at);
        return Err(status);
    }
    Ok(Block { at, size })
}

/// Whether a file system is FAT32.
fn is_wide(s: &State, system: usize) -> bool {
    let system = s.volumes.systems.get(system).and_then(Option::as_ref);
    system.is_some_and(|system| system.fat.volume().bits() == 32)
}

/// Finds what a path names. Its name is then the last one that was found, unless it is the root.
fn locate(s: &mut State, system: usize, path: &Path) -> Result<Entry, Status> {
    let mut entry = Entry::ROOT;
    for name in path.names() {
        if !entry.is_directory() {
            return Err(Status::NOT_FOUND);
        }
        let Block { at, size } = copy(s, system, entry.cluster)?;
        let wide = is_wide(s, system);
        let names = &mut s.volumes.names;
        let bytes = s.reach.bytes(at, size);
        let found = bytes.map(|bytes| look_up(names, bytes, wide, name));
        entry = Entry::of(names);
        let _ = s.memory.free_pool(at);
        if !found? {
            return Err(Status::NOT_FOUND);
        }
    }
    Ok(entry)
}

/// A date and a time of FAT. A date alone has the time 0.
#[allow(clippy::cast_possible_truncation)]
fn time(both: u64) -> Time {
    // Each field has the few bits that are left of it.
    let bits = |from: u32, count: u32| both >> from & !(u64::MAX << count);
    Time {
        year: bits(25, 7).saturating_add(1980) as u16,
        month: bits(21, 4) as u8,
        day: bits(16, 5) as u8,
        hour: bits(11, 5) as u8,
        minute: bits(5, 6) as u8,
        second: (bits(0, 5) << 1) as u8,
        padding: 0,
        nanosecond: 0,
        time_zone: Time::LOCAL,
        daylight: 0,
        padding_2: 0,
    }
}

/// What a file has beside its contents: its name is the one that was found last, or none.
struct About {
    info: FileInfo,
    name: [u16; LONGEST],
    length: usize,
}

impl About {
    fn new(s: &State, system: usize, entry: &Entry) -> Self {
        let mut name = [0; LONGEST];
        let mut length: usize = 0;
        if entry.cluster.is_some() {
            for (to, unit) in name.iter_mut().zip(s.volumes.names.name()) {
                *to = unit;
                length = length.saturating_add(1);
            }
        }
        let system = s.volumes.systems.get(system).and_then(Option::as_ref);
        let cluster = system.map_or(1, |system| system.fat.volume().cluster());
        let [created, written, read] = entry.times.map(time);
        let mut about = Self {
            info: FileInfo {
                size: 0,
                file_size: entry.size,
                physical_size: entry.size.checked_next_multiple_of(cluster).unwrap_or(0),
                created,
                read,
                written,
                // Those that UEFI knows: the bit of a volume's label is not among them.
                attributes: entry.attributes & 0x37,
            },
            name,
            length,
        };
        about.info.size = about.bytes();
        about
    }

    /// The bytes of all of it, with the zero at the end of the name.
    const fn bytes(&self) -> u64 {
        let name = self.length.saturating_add(1).saturating_mul(2);
        size_of::<FileInfo>().saturating_add(name) as u64
    }

    /// Puts it into memory.
    fn store(&self, reach: &mut Reach, at: Address) -> Result<(), Status> {
        reach.store(at, self.info)?;
        let place = at.saturating_add(size_of::<FileInfo>() as u64);
        store_text(reach, place, self.name.iter().copied().take(self.length))
    }
}

/// Puts text with a zero at its end into memory.
fn store_text(
    reach: &mut Reach,
    mut at: Address,
    text: impl Iterator<Item = u16>,
) -> Result<(), Status> {
    for unit in text.chain([0]) {
        reach.store(at, unit)?;
        at = at.saturating_add(2);
    }
    Ok(())
}

/// Opens what was found, and gives the address of its protocol.
fn make(s: &mut State, system: usize, path: Path, entry: &Entry) -> Result<Address, Status> {
    let free = s.volumes.files.open.iter().position(Option::is_none);
    let free = free.ok_or(Status::OUT_OF_RESOURCES)?;
    // Before a directory is read, which changes nothing here but takes longer.
    let about = About::new(s, system, entry);
    let sort = match entry.cluster {
        Some(cluster) if !entry.is_directory() => Sort::File {
            cluster,
            size: entry.size,
            position: 0,
            place: None,
        },
        cluster => Sort::Directory {
            copy: copy(s, system, cluster)?,
            slot: 0,
        },
    };
    let size = OWN.saturating_add(about.bytes());
    let made = s.memory.allocate_pool(Kind::BOOT_DATA, size);
    let interface = match made {
        Ok(interface) => interface,
        Err(status) => {
            if let Sort::Directory { copy, .. } = sort {
                let _ = s.memory.free_pool(copy.at);
            }
            return Err(status);
        }
    };
    let protocol = File {
        revision: File::REVISION,
        open,
        close,
        delete,
        read: read_file,
        write,
        get_position,
        set_position,
        get_info,
        set_info,
        flush,
    };
    s.reach.store(interface, protocol)?;
    about.store(&mut s.reach, interface.saturating_add(OWN))?;
    if let Some(place) = s.volumes.files.open.get_mut(free) {
        *place = Some(Open {
            interface,
            info: about.bytes(),
            system,
            path,
            sort,
        });
    }
    Ok(interface)
}

/// `OpenVolume`.
pub(crate) extern "efiapi" fn open_volume(this: Address, place: Address) -> Status {
    serve(|s| {
        let system = system(s, this)?;
        s.reach.can_store::<Address>(place)?;
        let root = make(s, system, Path::ROOT, &Entry::ROOT)?;
        s.reach.store(place, root)
    })
}

/// The place of the file system that has this protocol.
fn system(s: &State, this: Address) -> Result<usize, Status> {
    let mut systems = s.volumes.systems.iter();
    let found = systems.position(|system| system.as_ref().is_some_and(|v| v.interface == this));
    found.ok_or(Status::INVALID_PARAMETER)
}

/// The name of a file as a program gives it.
struct Name {
    units: [u16; LONGEST],
    length: usize,
}

impl Name {
    const fn new() -> Self {
        Self {
            units: [0; LONGEST],
            length: 0,
        }
    }

    /// Adds a character. `None` if there are too many.
    fn add(&mut self, unit: u16) -> Option<()> {
        *self.units.get_mut(self.length)? = unit;
        self.length = self.length.saturating_add(1);
        Some(())
    }

    /// Reads a string up to its zero.
    fn read(reach: &Reach, mut at: Address) -> Result<Self, Status> {
        let mut name = Self::new();
        loop {
            let (part, count) = reach.text(at)?;
            for &unit in part.iter().take(count.min(PART)) {
                if unit == 0 {
                    return Ok(name);
                }
                name.add(unit).ok_or(Status::INVALID_PARAMETER)?;
            }
            at = at.saturating_add((count as u64).saturating_mul(2));
        }
    }

    fn get(&self) -> &[u16] {
        self.units.get(..self.length).unwrap_or_default()
    }
}

/// `Open`.
extern "efiapi" fn open(
    this: Address,
    place: Address,
    name: Address,
    mode: u64,
    attributes: u64,
) -> Status {
    /// What UEFI knows, without that a file can only be read.
    const ATTRIBUTES: u64 = 0x36;
    serve(|s| {
        let &mut Open { system, path, .. } = s.volumes.files.live(this)?;
        s.reach.can_store::<Address>(place)?;
        let name = Name::read(&s.reach, name)?;
        let creates = mode == File::READ | File::WRITE | File::CREATE;
        let known = matches!(mode, File::READ | 3) || creates;
        if !known || (creates && attributes & !ATTRIBUTES != 0) || name.length == 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        if mode != File::READ {
            return Err(Status::WRITE_PROTECTED);
        }
        let path = path.go(name.get()).map_err(|_| Status::INVALID_PARAMETER)?;
        let entry = locate(s, system, &path)?;
        if name.get().last() == Some(&SEPARATOR) && !entry.is_directory() {
            return Err(Status::NOT_FOUND);
        }
        let made = make(s, system, path, &entry)?;
        s.reach.store(place, made)
    })
}

/// Closes a file.
fn end(s: &mut State, this: Address) -> Result<(), Status> {
    let mut files = s.volumes.files.open.iter_mut();
    let place = files.find(|open| open.is_some_and(|open| open.interface == this));
    let open = place.and_then(Option::take);
    let open = open.ok_or(Status::INVALID_PARAMETER)?;
    if let Sort::Directory { copy, .. } = open.sort {
        let _ = s.memory.free_pool(copy.at);
    }
    let _ = s.memory.free_pool(open.interface);
    Ok(())
}

/// `Close`.
extern "efiapi" fn close(this: Address) -> Status {
    serve(|s| end(s, this))
}

/// `Delete`, which closes the file and deletes nothing. UEFI has it say so with a warning.
extern "efiapi" fn delete(this: Address) -> Status {
    serve(|s| end(s, this).and(Err(Status::WARN_DELETE_FAILURE)))
}

/// `Read`: the next bytes of a file, or the next entry of a directory.
extern "efiapi" fn read_file(this: Address, size_place: Address, data: Address) -> Status {
    serve(|s| {
        let &mut Open { system, sort, .. } = s.volumes.files.live(this)?;
        let room: u64 = s.reach.load(size_place)?;
        s.reach.can_store::<u64>(size_place)?;
        let (done, now) = match sort {
            Sort::File {
                cluster,
                size,
                position,
                place,
            } => {
                let left = size.checked_sub(position).ok_or(Status::DEVICE_ERROR)?;
                let count = left.min(room);
                if count == 0 {
                    (0, sort)
                } else {
                    let place = read(s, system, |r| {
                        let to = r.reach.bytes_mut(data, count)?;
                        let file = (cluster, size);
                        let done = r.fat.read(&mut r.reader, file, place, position, to);
                        Ok(done.map_err(status)?.1)
                    })?;
                    let sort = Sort::File {
                        cluster,
                        size,
                        position: position.saturating_add(count),
                        place: Some(place),
                    };
                    (count, sort)
                }
            }
            Sort::Directory { copy, slot } => {
                let wide = is_wide(s, system);
                let bytes = s.reach.bytes(copy.at, copy.size)?;
                let names = &mut s.volumes.names;
                if names.next(bytes, wide, Wanted::Files, slot) {
                    let slot = names.slot().saturating_add(1);
                    let entry = Entry::of(names);
                    let about = About::new(s, system, &entry);
                    if room < about.bytes() {
                        s.reach.store(size_place, about.bytes())?;
                        return Err(Status::BUFFER_TOO_SMALL);
                    }
                    // All of it, or nothing is written.
                    s.reach.bytes_mut(data, about.bytes())?;
                    about.store(&mut s.reach, data)?;
                    (about.bytes(), Sort::Directory { copy, slot })
                } else {
                    (0, sort)
                }
            }
        };
        s.volumes.files.get(this)?.sort = now;
        s.reach.store(size_place, done)
    })
}

/// `Write`.
extern "efiapi" fn write(this: Address, _size: Address, _data: Address) -> Status {
    serve(|s| match s.volumes.files.live(this)?.sort {
        Sort::File { .. } => Err(Status::WRITE_PROTECTED),
        Sort::Directory { .. } => Err(Status::UNSUPPORTED),
    })
}

/// `GetPosition`, which a directory has not.
extern "efiapi" fn get_position(this: Address, place: Address) -> Status {
    serve(|s| match s.volumes.files.live(this)?.sort {
        Sort::File { position, .. } => s.reach.store(place, position),
        Sort::Directory { .. } => Err(Status::UNSUPPORTED),
    })
}

/// `SetPosition`. A directory can only be read from the beginning again. As in EDK II, the
/// firmware reads it from the disk only when it is opened.
extern "efiapi" fn set_position(this: Address, new: u64) -> Status {
    serve(|s| {
        match &mut s.volumes.files.live(this)?.sort {
            Sort::File { size, position, .. } => {
                *position = if new == u64::MAX { *size } else { new };
            }
            Sort::Directory { slot, .. } if new == 0 => *slot = 0,
            Sort::Directory { .. } => return Err(Status::UNSUPPORTED),
        }
        Ok(())
    })
}

/// Looks for the label of a volume, which then is the last name that was found. Gives whether
/// there is one.
fn label(s: &mut State, system: usize) -> Result<bool, Status> {
    let Block { at, size } = copy(s, system, None)?;
    let wide = is_wide(s, system);
    let names = &mut s.volumes.names;
    let bytes = s.reach.bytes(at, size);
    let found = bytes.map(|bytes| names.next(bytes, wide, Wanted::Label, 0));
    let _ = s.memory.free_pool(at);
    found
}

/// `GetInfo`.
extern "efiapi" fn get_info(
    this: Address,
    sort: Address,
    size_place: Address,
    data: Address,
) -> Status {
    serve(|s| {
        let &mut Open { system, info, .. } = s.volumes.files.live(this)?;
        let sort: Guid = s.reach.load(sort)?;
        let room: u64 = s.reach.load(size_place)?;
        s.reach.can_store::<u64>(size_place)?;
        // How many bytes come before a label.
        let before = match sort {
            FILE_INFO => 0,
            FILE_SYSTEM_INFO => FileSystemInfo::BYTES,
            VOLUME_LABEL => 0,
            _ => return Err(Status::UNSUPPORTED),
        };
        let labeled = sort != FILE_INFO && label(s, system)?;
        let needed = if sort == FILE_INFO {
            info
        } else {
            let units = if labeled {
                s.volumes.names.short().count()
            } else {
                0
            };
            let label = units.saturating_add(1).saturating_mul(2);
            before.saturating_add(label) as u64
        };
        if room < needed {
            s.reach.store(size_place, needed)?;
            return Err(Status::BUFFER_TOO_SMALL);
        }
        // All of it, or nothing is written.
        s.reach.bytes_mut(data, needed)?;
        if sort == FILE_INFO {
            s.reach.copy(this.saturating_add(OWN), data, needed)?;
            return s.reach.store(size_place, needed);
        }
        if sort == FILE_SYSTEM_INFO {
            let system = s.volumes.systems.get(system).and_then(Option::as_ref);
            let volume = system.ok_or(Status::INVALID_PARAMETER)?.fat.volume();
            let info = FileSystemInfo {
                size: needed,
                read_only: 1,
                padding: [0; 7],
                volume_size: volume.clusters().saturating_mul(volume.cluster()),
                // Nothing can be written, so nothing is free.
                free_space: 0,
                block_size: u32::try_from(volume.cluster()).unwrap_or(0),
                label: [0; 2],
            };
            let bytes = info_bytes(&info);
            s.reach
                .bytes_mut(data, before as u64)?
                .copy_from_slice(&bytes);
        }
        let names = &s.volumes.names;
        let units = names.short().take(if labeled { LONGEST } else { 0 });
        store_text(&mut s.reach, data.saturating_add(before as u64), units)?;
        s.reach.store(size_place, needed)
    })
}

/// The bytes before the label. A copy of the whole structure would write more than there may be
/// room for.
fn info_bytes(info: &FileSystemInfo) -> [u8; FileSystemInfo::BYTES] {
    let mut bytes = [0; FileSystemInfo::BYTES];
    let words = [
        info.size,
        info.read_only.into(),
        info.volume_size,
        info.free_space,
        info.block_size.into(),
    ];
    let from = words.into_iter().flat_map(u64::to_le_bytes);
    bytes.iter_mut().zip(from).for_each(|(to, from)| *to = from);
    bytes
}

/// `SetInfo`.
extern "efiapi" fn set_info(this: Address, sort: Address, _size: u64, _data: Address) -> Status {
    serve(|s| {
        s.volumes.files.live(this)?;
        Err(match s.reach.load::<Guid>(sort)? {
            FILE_INFO | FILE_SYSTEM_INFO | VOLUME_LABEL => Status::WRITE_PROTECTED,
            _ => Status::UNSUPPORTED,
        })
    })
}

/// `Flush`.
extern "efiapi" fn flush(this: Address) -> Status {
    serve(|s| {
        s.volumes.files.live(this)?;
        Err(Status::WRITE_PROTECTED)
    })
}

/// Where a file begins, and its size.
pub(crate) type Contents = (u64, u64);

/// The first file system that has a file with this path, and what the file is.
pub(crate) fn first(s: &mut State, path: &Path) -> Option<(usize, Contents)> {
    (0..SYSTEMS).find_map(|system| {
        let entry = locate(s, system, path).ok()?;
        let cluster = entry.cluster.filter(|_| !entry.is_directory())?;
        Some((system, (cluster, entry.size)))
    })
}

/// Reads the first bytes of a file, as many as there is place for, into memory of the firmware.
pub(crate) fn read_into(
    s: &mut State,
    system: usize,
    file: Contents,
    to: &mut [u8],
) -> Result<(), Status> {
    read(s, system, |r| {
        let done = r.fat.read(&mut r.reader, file, None, 0, to);
        done.map(|_| ()).map_err(status)
    })
}

/// Reads all of the file that a device path names into new memory. Gives its address and its
/// size.
pub(crate) fn read_whole(s: &mut State, path: Address) -> Result<(Address, u64), Status> {
    let (handle, rest) = locate_path(s, protocol(FILE_SYSTEM), path)?;
    let interface = s.handles.find(handle, protocol(FILE_SYSTEM));
    // A file system of a program is not one of these.
    let system = interface.map_err(|_| Status::NOT_FOUND)?;
    let system = system_of(s, system)?;
    let file = named(path_bytes(&s.reach, rest)?)?;
    let entry = locate(s, system, &file)?;
    let (Some(cluster), false) = (entry.cluster, entry.is_directory()) else {
        return Err(Status::NOT_FOUND);
    };
    let at = s.memory.allocate_pool(Kind::BOOT_DATA, entry.size)?;
    let done = read(s, system, |r| {
        let to = r.reach.bytes_mut(at, entry.size)?;
        let file = (cluster, entry.size);
        let done = r.fat.read(&mut r.reader, file, None, 0, to);
        done.map_err(status)
    });
    match done {
        Ok(_) => Ok((at, entry.size)),
        Err(status) => {
            let _ = s.memory.free_pool(at);
            Err(status)
        }
    }
}

/// The place of a file system, where another status says that it is not one of the firmware's.
fn system_of(s: &State, interface: Address) -> Result<usize, Status> {
    system(s, interface).map_err(|_| Status::NOT_FOUND)
}

/// The file that the rest of a device path names. There can be several nodes, each going on from
/// the one before.
fn named(mut nodes: &[u8]) -> Result<Path, Status> {
    let mut path = Path::ROOT;
    // Each node has four bytes or more.
    for _ in 0..LONGEST_PATH {
        let (node, rest) = split(nodes).ok_or(Status::INVALID_PARAMETER)?;
        if node.is_end() {
            return Ok(path);
        }
        // A file path among the media.
        if (node.kind, node.sub) != (4, 4) {
            return Err(Status::UNSUPPORTED);
        }
        let mut name = Name::new();
        let (units, _) = node.data.as_chunks::<2>();
        for unit in units.iter().map(|unit| u16::from_le_bytes(*unit)) {
            if unit == 0 {
                break;
            }
            name.add(unit).ok_or(Status::NOT_FOUND)?;
        }
        path = path.go(name.get()).map_err(|_| Status::NOT_FOUND)?;
        nodes = rest;
    }
    Err(Status::NOT_FOUND)
}

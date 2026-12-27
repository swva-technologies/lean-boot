// SPDX-License-Identifier: MIT
//! Programs: loading them from memory and from files, starting and ending them (UEFI 2.11, section 7.4).
//!
//! What to copy where, and which words to relocate, is decided by the proved core behind
//! [`lean_boot_loader`]. Here its plan is carried out.

use core::fmt::Write;
use core::ops::Range;

use lean_boot_loader::{Access, Next, Part, Refusal};
use lean_boot_mapping::{Need, PAGE, Use};
use lean_boot_memory::Kind;
use lean_boot_uefi::files::{LOAD_FILE, LOAD_FILE_2};
use lean_boot_uefi::protocols::{DEVICE_PATH, LOADED_IMAGE, LOADED_IMAGE_DEVICE_PATH, LoadedImage};
use lean_boot_uefi::{Address, Guid, Handle, Status};

use crate::protocols::{install, locate_path, path_bytes, protocol, take};
use crate::registers::Console;
use crate::services::serve;
use crate::state::{State, with};
use crate::{calls, controllers, files, filesystems, processor, secure_boot, time};

/// How many programs can be loaded at a time.
pub(crate) const IMAGES: usize = 16;
/// The subsystem of an application, which goes when it ends.
const APPLICATION: u64 = 10;

/// How far a program is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stage {
    Loaded,
    /// It runs, or it is a driver that stays.
    Started,
    /// None of its code is called any more, and only its memory is left to be given back.
    Over,
}

/// A loaded program.
#[derive(Clone, Copy)]
struct Image {
    handle: Handle,
    /// The address of its first page.
    start: u64,
    /// How many pages it has.
    pages: u64,
    entry: u64,
    subsystem: u64,
    /// The block with its `EFI_LOADED_IMAGE_PROTOCOL` and its device paths.
    block: Address,
    /// Its whole device path in that block, or 0.
    path: Address,
    stage: Stage,
    /// The place of the program that was running when it started, if any.
    before: Option<usize>,
    /// What it gave `Exit`: the size and the address.
    exit_data: (u64, Address),
}

/// All programs.
pub(crate) struct Images {
    images: [Option<Image>; IMAGES],
    /// The place of the one that was started last and has not ended.
    running: Option<usize>,
    /// The firmware's own handle.
    firmware: Handle,
}

impl Images {
    /// None yet.
    pub(crate) const fn new() -> Self {
        Self {
            images: [None; IMAGES],
            running: None,
            firmware: 0,
        }
    }

    /// The firmware's own handle, which is the parent of the first program.
    pub(crate) const fn firmware(&self) -> Handle {
        self.firmware
    }

    /// The place of a program.
    fn place(&self, handle: Handle) -> Option<usize> {
        let mut images = self.images.iter();
        images.position(|i| i.is_some_and(|i| i.handle == handle))
    }

    fn get(&mut self, handle: Handle) -> Result<(usize, &mut Image), Status> {
        let place = self.place(handle).ok_or(Status::INVALID_PARAMETER)?;
        let image = self.images.get_mut(place).and_then(Option::as_mut);
        image
            .map(|image| (place, image))
            .ok_or(Status::INVALID_PARAMETER)
    }
}

/// Puts the firmware's own image among the handles.
pub(crate) fn name_firmware(s: &mut State, whole: &Range<u64>) -> Result<(), Status> {
    let image = LoadedImage {
        revision: LoadedImage::REVISION,
        padding: 0,
        parent: 0,
        system_table: s.system,
        device: 0,
        file_path: 0,
        reserved: 0,
        options_size: 0,
        padding_2: 0,
        options: 0,
        base: whole.start,
        size: whole.end.saturating_sub(whole.start),
        code_type: Kind::BOOT_CODE.0,
        data_type: Kind::BOOT_DATA.0,
        unload: 0,
    };
    let size = size_of::<LoadedImage>() as u64;
    let block = s.memory.allocate_pool(Kind::BOOT_DATA, size)?;
    s.reach.store(block, image)?;
    s.images.firmware = install(s, None, protocol(LOADED_IMAGE), block)?;
    Ok(())
}

/// Whether memory of a kind can hold code that a program puts there (decision D8).
pub(crate) const fn is_for_code(kind: Kind) -> bool {
    matches!(kind, Kind::LOADER_CODE | Kind::BOOT_CODE)
}

/// Gives pages of a program back. They are data again first.
pub(crate) fn free_pages(s: &mut State, start: u64, pages: u64) -> Result<(), Status> {
    // Only what is mapped as memory can have been given out. Code among it needs its entries
    // divided at the edges, before anything changes, because then nothing can fail after.
    let length = pages.saturating_mul(PAGE);
    let plain = s.reach.tables().usable(start, length, Need::Data);
    if !plain && s.reach.tables().usable(start, length, Need::Read) {
        let divided = s.reach.tables().divide(start, pages);
        divided.map_err(|_| Status::OUT_OF_RESOURCES)?;
    }
    s.memory.free_pages(start, pages)?;
    if !plain {
        let _ = s.reach.tables().permit(start, pages, Use::Data);
    }
    Ok(())
}

/// Reads a file, puts the program in its own memory, and gives it a handle. With Secure Boot, the file
/// has to be in memory of the firmware's own, since some bytes of it change.
///
/// `path` is its device path, or 0.
fn load(s: &mut State, parent: Handle, path: Address, file: Range<u64>) -> Result<Handle, Status> {
    let empty = s.images.images.iter().position(Option::is_none);
    let place = empty.ok_or(Status::OUT_OF_RESOURCES)?;
    let file = secure_boot::check(s, file)?;
    let bytes = s
        .reach
        .bytes(file.start, file.end.saturating_sub(file.start))?;
    let program = match lean_boot_loader::open(bytes, s.loader) {
        Ok(program) => program,
        Err(refusal) => {
            let (why, status) = match refusal {
                Refusal::Foreign => ("not a UEFI program for this machine", Status::UNSUPPORTED),
                Refusal::Malformed => ("malformed", Status::LOAD_ERROR),
                Refusal::WritableCode => (
                    "refused: a section is both writable and executable",
                    Status::LOAD_ERROR,
                ),
                Refusal::TooMany => ("refused: it has too many sections", Status::LOAD_ERROR),
            };
            let _ = writeln!(Console, "the program at {:#x} is {why}", file.start);
            return Err(status);
        }
    };
    let (entry, subsystem) = (program.entry(), program.subsystem());
    let (pages, align) = (program.pages(), program.align());
    let (code, data) = if subsystem == APPLICATION {
        (Kind::LOADER_CODE, Kind::LOADER_DATA)
    } else {
        (Kind::BOOT_CODE, Kind::BOOT_DATA)
    };
    let base = s.memory.allocate_aligned(code, pages, align)?;
    let range = base..base.saturating_add(pages.saturating_mul(PAGE));
    let mut block = 0;
    let loaded = carry_out(s, file, &range).and_then(|()| {
        let about = About {
            parent,
            path,
            code,
            data,
        };
        let path;
        (block, path) = describe(s, &about, &range)?;
        Ok((name(s, block, path)?, path))
    });
    let (handle, path) = match loaded {
        Ok(loaded) => loaded,
        Err(status) => {
            if block != 0 {
                let _ = s.memory.free_pool(block);
            }
            let _ = free_pages(s, base, pages);
            return Err(status);
        }
    };
    let _ = writeln!(Console, "a program of {pages} pages is at {base:#x}");
    if let Some(image) = s.images.images.get_mut(place) {
        *image = Some(Image {
            handle,
            start: base,
            pages,
            entry: base.saturating_add(entry),
            subsystem,
            block,
            path,
            stage: Stage::Loaded,
            before: None,
            exit_data: (0, 0),
        });
    }
    Ok(handle)
}

/// Copies the parts, relocates the words, and gives each page the access it needs.
fn carry_out(s: &mut State, file: Range<u64>, range: &Range<u64>) -> Result<(), Status> {
    let pages = range.end.saturating_sub(range.start).div_ceil(PAGE);
    let edges = s.reach.tables().divide(range.start, pages);
    edges.map_err(|_| Status::OUT_OF_RESOURCES)?;
    let (bytes, memory) = s.reach.split(file, range.clone())?;
    // The bytes are the same as before, since nothing else runs, and so is the answer.
    let program = lean_boot_loader::open(bytes, s.loader);
    let mut program = program.map_err(|_| Status::LOAD_ERROR)?;
    memory.fill(0);
    for part in program.parts() {
        let slice = |start: u64, length: u64| {
            let start = usize::try_from(start).ok()?;
            Some(start..start.checked_add(usize::try_from(length).ok()?)?)
        };
        let from = slice(part.source, part.length).and_then(|r| bytes.get(r));
        let to = slice(part.first.saturating_mul(PAGE), part.length);
        let to = to.and_then(|r| memory.get_mut(r));
        let (Some(from), Some(to)) = (from, to) else {
            return Err(Status::LOAD_ERROR);
        };
        to.copy_from_slice(from);
    }
    let moved = range.start.wrapping_sub(program.base());
    // Each word takes 2 bytes or more of the file, so there are no more than this.
    for _ in 0..=bytes.len() >> 1 {
        let offset = match program.next_word() {
            Next::Word(offset) => usize::try_from(offset),
            Next::Finished => {
                let mut parts = [None; lean_boot_loader::PARTS];
                for (to, part) in parts.iter_mut().zip(program.parts()) {
                    *to = Some(part);
                }
                return permit(s, parts.iter().flatten(), range.start);
            }
            Next::Malformed => return Err(Status::LOAD_ERROR),
        };
        let word = offset.ok().and_then(|at| memory.get_mut(at..));
        let word = word.and_then(<[u8]>::first_chunk_mut::<8>);
        let word = word.ok_or(Status::LOAD_ERROR)?;
        *word = u64::from_le_bytes(*word).wrapping_add(moved).to_le_bytes();
    }
    Err(Status::LOAD_ERROR)
}

/// Gives the pages of each part the access it needs. What lies between parts stays data. The
/// table's entries are divided at the edges of the program, but not of its parts.
fn permit<'p>(
    s: &mut State,
    parts: impl Iterator<Item = &'p Part>,
    base: u64,
) -> Result<(), Status> {
    for part in parts.filter(|part| part.pages != 0) {
        let start = base.saturating_add(part.first.saturating_mul(PAGE));
        let end = start.saturating_add(part.pages.saturating_mul(PAGE));
        let purpose = match part.access {
            Access::Constants => Use::Constants,
            Access::Data => Use::Data,
            Access::Code => {
                processor::publish_code(start, end);
                Use::Code
            }
        };
        let set = s.reach.tables().permit(start, part.pages, purpose);
        set.map_err(|_| Status::OUT_OF_RESOURCES)?;
    }
    Ok(())
}

/// What is said of a program besides where it is.
struct About {
    parent: Handle,
    path: Address,
    code: Kind,
    data: Kind,
}

/// Makes the block with the program's `EFI_LOADED_IMAGE_PROTOCOL`, then the whole device path,
/// and then the part of it that follows the device. Gives its address, and that of the path.
fn describe(
    s: &mut State,
    about: &About,
    range: &Range<u64>,
) -> Result<(Address, Address), Status> {
    const OWN: u64 = size_of::<LoadedImage>() as u64;
    let length = if about.path == 0 {
        0
    } else {
        path_bytes(&s.reach, about.path)?.len() as u64
    };
    let block = s
        .memory
        .allocate_pool(Kind::BOOT_DATA, OWN.saturating_add(length))?;
    let whole = block.saturating_add(OWN);
    let (mut path, mut device, mut file_path) = (0, 0, 0);
    if length != 0 {
        s.reach.copy(about.path, whole, length)?;
        path = whole;
        (device, file_path) = locate_path(s, protocol(DEVICE_PATH), whole).unwrap_or((0, whole));
    }
    let image = LoadedImage {
        revision: LoadedImage::REVISION,
        padding: 0,
        parent: about.parent,
        system_table: s.system,
        device,
        file_path,
        reserved: 0,
        options_size: 0,
        padding_2: 0,
        options: 0,
        base: range.start,
        size: range.end.saturating_sub(range.start),
        code_type: about.code.0,
        data_type: about.data.0,
        unload: 0,
    };
    s.reach.store(block, image)?;
    Ok((block, path))
}

/// Makes a program's handle.
fn name(s: &mut State, block: Address, path: Address) -> Result<Handle, Status> {
    let handle = install(s, None, protocol(LOADED_IMAGE), block)?;
    let named = install(s, Some(handle), protocol(LOADED_IMAGE_DEVICE_PATH), path);
    if named.is_err() {
        let _ = take(s, handle, protocol(LOADED_IMAGE), block);
    }
    named
}

/// Takes a program that does not run any more out of memory. If the memory map has no room for
/// that, the program is still there, and can be unloaded later.
fn remove(s: &mut State, handle: Handle) -> Result<(), Status> {
    let (place, image) = s.images.get(handle)?;
    image.stage = Stage::Over;
    let image = *image;
    let end = image.start.saturating_add(image.pages.saturating_mul(PAGE));
    // Nothing may call its functions any more.
    s.events.close_within(image.start, end);
    s.devices.terminal.forget_within(image.start, end);
    s.watches.end(|event| !s.events.exists(event));
    let freed = free_pages(s, image.start, image.pages);
    if freed == Err(Status::OUT_OF_RESOURCES) {
        return freed;
    }
    if let Some(place) = s.images.images.get_mut(place) {
        *place = None;
    }
    s.uses
        .forget(|u| u.agent == handle || u.target.handle == handle);
    for (id, interface) in [
        (LOADED_IMAGE, image.block),
        (LOADED_IMAGE_DEVICE_PATH, image.path),
    ] {
        let _ = take(s, handle, protocol(id), interface);
    }
    let _ = s.memory.free_pool(image.block);
    // It is an error if the program has given its own pages back.
    freed
}

/// Connects drivers to the handles that were made or changed after there were `count` changes.
/// UEFI has `StartImage` do this for old drivers, which leave it to the firmware.
fn connect_changed(count: u64) {
    // Handles count up. Those that drivers make meanwhile are left to the drivers, so this
    // ends.
    let newest = with(|s| s.changes.since(count).max()).unwrap_or(0);
    let mut last = 0;
    while let Some(handle) = with(|s| {
        let changed = s.changes.since(count);
        changed.filter(|&h| last < h && h <= newest).min()
    }) {
        let _ = controllers::connect(handle, &[], 0, true);
        last = handle;
    }
}

/// Checks the parent of a program, and the place for its handle.
fn can_load(s: &mut State, parent: Handle, place: Address) -> Result<(), Status> {
    s.reach.can_store::<Handle>(place)?;
    let found = s.handles.find(parent, protocol(LOADED_IMAGE));
    found.map(|_| ()).map_err(|_| Status::INVALID_PARAMETER)
}

/// Loads a program from a block of the firmware's that holds its file, and gives the block back.
fn load_block(
    s: &mut State,
    parent: Handle,
    path: Address,
    (at, size): (Address, u64),
    place: Address,
) -> Result<(), Status> {
    // If a program had to be asked for the file, it could have changed what was checked before.
    let checked = can_load(s, parent, place);
    let loaded = checked.and_then(|()| load(s, parent, path, at..at.saturating_add(size)));
    let _ = s.memory.free_pool(at);
    s.reach.store(place, loaded?)
}

/// `LoadImage`. The file is in memory, or the path names one in a file system of the firmware's,
/// or a program has a way to load what the path names.
pub(crate) extern "efiapi" fn load_image(
    boot_policy: u8,
    parent: Handle,
    path: Address,
    source: Address,
    size: u64,
    place: Address,
) -> Status {
    let mut missing = false;
    let done = serve(|s| {
        can_load(s, parent, place)?;
        if path == 0 && source == 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        if source == 0 {
            let file = files::read_whole(s, path);
            missing = file.is_err();
            return load_block(s, parent, path, file?, place);
        }
        let end = source.checked_add(size).ok_or(Status::INVALID_PARAMETER)?;
        if secure_boot::list(&s.reach).is_some() {
            // The memory is the caller's, so a copy is what gets checked and loaded.
            let copy = s.memory.allocate_pool(Kind::BOOT_DATA, size)?;
            if let Err(status) = s.reach.copy(source, copy, size) {
                let _ = s.memory.free_pool(copy);
                return Err(status);
            }
            return load_block(s, parent, path, (copy, size), place);
        }
        let handle = load(s, parent, path, source..end)?;
        s.reach.store(place, handle)
    });
    if !missing {
        return done;
    }
    // The second protocol is never for a boot option.
    for guid in [LOAD_FILE_2, LOAD_FILE] {
        if guid == LOAD_FILE_2 && boot_policy != 0 {
            continue;
        }
        if let Ok(file) = ask_program(guid, boot_policy, path) {
            return serve(|s| load_block(s, parent, path, file, place));
        }
    }
    done
}

/// Has a program load what a path names, into new memory. Gives the address and the size.
fn ask_program(guid: Guid, boot_policy: u8, path: Address) -> Result<(Address, u64), Status> {
    let mut found = (0, 0, 0);
    let known = serve(|s| {
        let (handle, rest) = locate_path(s, protocol(guid), path)?;
        let interface = s.handles.find(handle, protocol(guid));
        let interface = interface.map_err(|_| Status::NOT_FOUND)?;
        let function: Address = s.reach.load(interface)?;
        if !s.reach.is_code(function) {
            return Err(Status::NOT_FOUND);
        }
        found = (function, interface, rest);
        Ok(())
    });
    known.done()?;
    let (function, interface, rest) = found;
    let mut size = 0;
    let told = calls::load_file(function, interface, rest, boot_policy, &mut size, 0);
    if told != Status::BUFFER_TOO_SMALL {
        return Err(Status::NOT_FOUND);
    }
    let (room, mut at) = (size, 0);
    let allocated = serve(|s| {
        at = s.memory.allocate_pool(Kind::BOOT_DATA, room)?;
        Ok(())
    });
    allocated.done()?;
    let done = calls::load_file(function, interface, rest, boot_policy, &mut size, at);
    if done == Status::SUCCESS && size <= room {
        return Ok((at, size));
    }
    let _ = serve(|s| s.memory.free_pool(at));
    Err(Status::NOT_FOUND)
}

/// `StartImage`. It comes back when the program has ended and drivers are connected to what it
/// has made.
pub(crate) extern "efiapi" fn start_image(
    handle: Handle,
    size_place: Address,
    data_place: Address,
) -> Status {
    let mut start = None;
    let mut changes = 0;
    // UEFI ignores the place for the size if the data is not asked for.
    let size_place = if data_place == 0 { 0 } else { size_place };
    let ready = serve(|s| {
        if size_place != 0 {
            s.reach.can_store::<u64>(size_place)?;
        }
        if data_place != 0 {
            s.reach.can_store::<Address>(data_place)?;
        }
        let before = s.images.running;
        let (place, image) = s.images.get(handle)?;
        if image.stage != Stage::Loaded {
            return Err(Status::INVALID_PARAMETER);
        }
        image.stage = Stage::Started;
        image.before = before;
        start = Some((place, image.entry, s.system, s.events.tpl()));
        changes = s.changes.count();
        s.images.running = Some(place);
        Ok(())
    });
    let (Status::SUCCESS, Some((place, entry, system, level))) = (ready, start) else {
        return ready;
    };
    let status = calls::enter(place, entry, handle, system);
    with(|s| {
        if s.ended {
            crate::start::stop("a program came back after it had ended boot services");
        }
        let Ok((_, &mut image)) = s.images.get(handle) else {
            return;
        };
        s.images.running = image.before;
        let (size, data) = image.exit_data;
        if data_place == 0 {
            let _ = s.memory.free_pool(data);
        } else {
            let _ = s.reach.store(data_place, data);
        }
        if size_place != 0 {
            let _ = s.reach.store(size_place, size);
        }
        if image.subsystem == APPLICATION || status.is_error() {
            let _ = remove(s, handle);
        }
    });
    time::return_to(level);
    filesystems::look_again();
    connect_changed(changes);
    status
}

/// `Exit`. It comes back only if it is refused, or if the program has not started.
pub(crate) extern "efiapi" fn exit(
    handle: Handle,
    status: Status,
    size: u64,
    data: Address,
) -> Status {
    let mut running = None;
    let done = serve(|s| {
        let now = s.images.running;
        let (place, image) = s.images.get(handle)?;
        if image.stage != Stage::Started {
            return remove(s, handle);
        }
        if now != Some(place) {
            return Err(Status::INVALID_PARAMETER);
        }
        // UEFI has the data only with an error.
        if status != Status::SUCCESS && size != 0 {
            image.exit_data = (size, data);
        }
        running = Some(place);
        Ok(())
    });
    match running {
        Some(place) => calls::leave(place, status),
        None => done,
    }
}

/// `UnloadImage`.
pub(crate) extern "efiapi" fn unload_image(handle: Handle) -> Status {
    let mut function = 0;
    let known = serve(|s| {
        let (_, image) = s.images.get(handle)?;
        let (stage, block) = (image.stage, image.block);
        if stage == Stage::Started {
            function = s.reach.load::<LoadedImage>(block)?.unload;
            // A program that runs, or a driver that cannot go.
            if !s.reach.is_code(function) {
                return Err(Status::UNSUPPORTED);
            }
        }
        Ok(())
    });
    known
        .done()
        .and_then(|()| {
            if function != 0 {
                calls::unload(function, handle).done()?;
            }
            serve(|s| remove(s, handle)).done()
        })
        .into()
}

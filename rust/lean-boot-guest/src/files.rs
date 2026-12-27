// SPDX-License-Identifier: MIT
//! Partitions, files, programs that come from files, and the order of letters. The host makes the
//! disks, each volume with the same files, and lists what it made in `scripts/test_firmware.py`.

use core::fmt::Write as _;
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

use lean_boot_uefi::devices::{BLOCK_IO, BlockIo, Media, PATH_UTILITIES, PathUtilities};
use lean_boot_uefi::files::{
    COLLATION, Collation, FILE_INFO, FILE_SYSTEM, FILE_SYSTEM_INFO, File, FileInfo, FileSystem,
    LOAD_FILE, LOAD_FILE_2, LoadFile, Time, VOLUME_LABEL,
};
use lean_boot_uefi::protocols::{DEVICE_PATH, LoadedImage};
use lean_boot_uefi::{Address, Guid, Handle, Status};

use crate::child;
use crate::devices::{ask, protocol, text};
use crate::guest::{
    ABORTED, Console, NOWHERE, Options, at, call, conclude, handle, read, same, write,
};
use crate::handles::{A, install, uninstall};
use crate::images::{about, free, free_with_regions, start};
use crate::memory::pool;

const DONE: Status = Status::SUCCESS;
const BAD: Status = Status::INVALID_PARAMETER;
const MISSING: Status = Status::NOT_FOUND;
/// Room for the longest information about a file.
const ROOM: u64 = 1024;
/// The file in pieces: its name, its size, and a byte of it.
const PIECES: &str = "Fragmented data.bin";
const PIECES_SIZE: u64 = 200_003;
const fn piece(i: u64) -> u8 {
    ((i * 31) ^ (i >> 8)) as u8
}
/// A file with five bytes, and a name that no short one can stand for.
const ODD: &str = "Ünïcode ✓ name.txt";
/// How many files the large directory has.
const MANY: u64 = 150;
/// When every file was written.
const WRITTEN: Time = Time {
    year: 2026,
    month: 12,
    day: 24,
    hour: 17,
    minute: 16,
    second: 34,
    padding: 0,
    nanosecond: 0,
    time_zone: Time::LOCAL,
    daylight: 0,
    padding_2: 0,
};

/// All handles with a protocol, up to 32, and how many there are.
fn handles(guid: &Guid) -> ([Handle; 32], usize) {
    let (mut found, mut size) = ([0; 32], 256_u64);
    let place = at(found.as_mut_ptr());
    let status = call!(locate_handle(2, at(guid), 0, at(&raw mut size), place));
    let count = if status == DONE { size as usize / 8 } else { 0 };
    (found, count)
}

/// An open file or directory.
#[derive(Clone, Copy)]
struct Opened(Address);

impl Opened {
    fn root(system: Address) -> Self {
        let mut root = 0;
        let volume = read::<FileSystem>(system);
        same!(ask!(volume, open_volume(system, at(&raw mut root))), DONE);
        Self(root)
    }

    fn calls(self) -> File {
        read(self.0)
    }

    /// Opens a path with a mode.
    fn try_open(self, path: &str, mode: u64) -> (Status, Self) {
        let (mut found, name) = (0, text::<300>(path));
        let place = at(&raw mut found);
        let status = ask!(self.calls(), open(self.0, place, at(&name), mode, 0));
        (status, Self(found))
    }

    /// Opens a path that is there.
    fn open(self, path: &str) -> Self {
        let (status, found) = self.try_open(path, File::READ);
        same!(status, DONE);
        found
    }

    fn close(self) {
        same!(ask!(self.calls(), close(self.0)), DONE);
    }

    /// Reads up to so many bytes. Gives how many it says that there were.
    fn read(self, size: u64, to: Address) -> (Status, u64) {
        let mut size = size;
        let status = ask!(self.calls(), read(self.0, at(&raw mut size), to));
        (status, size)
    }

    fn position(self) -> u64 {
        let mut position = 0;
        let status = ask!(self.calls(), get_position(self.0, at(&raw mut position)));
        same!(status, DONE);
        position
    }

    fn go(self, position: u64) -> Status {
        ask!(self.calls(), set_position(self.0, position))
    }

    /// Information of a sort, with room for so many bytes.
    fn info(self, sort: &Guid, room: u64, to: Address) -> (Status, u64) {
        let mut size = room;
        let place = at(&raw mut size);
        let status = ask!(self.calls(), get_info(self.0, at(sort), place, to));
        (status, size)
    }
}

/// Whether there is this text at an address, with a zero after it.
fn says(at: Address, text: &str) -> bool {
    let units = text.encode_utf16().chain([0]);
    (at..)
        .step_by(2)
        .zip(units)
        .all(|(at, unit)| read::<u16>(at) == unit)
}

pub(crate) fn test(options: &Options) -> Status {
    let before = free_with_regions();
    blocks();
    let (found, count) = handles(&FILE_SYSTEM);
    same!(count, 7);
    for &handle in &found[..count] {
        let system = protocol(handle, &FILE_SYSTEM);
        same!(protocol(handle, &DEVICE_PATH) != 0, true);
        volume(system);
        listings(system);
        contents(system, options);
        paths(system);
        refusals(system);
        program(handle, options);
        same!(free(), before);
    }
    limit(protocol(found[0], &FILE_SYSTEM));
    changes(&found[..count]);
    tables(options);
    loader(options);
    collation();
    same!(free(), before);
    let _ = conclude("files");
    // No other part is to follow.
    ABORTED
}

/// What each partition holds is what its disk holds there.
fn blocks() {
    let (found, count) = handles(&BLOCK_IO);
    // Four disks, with four partitions, two, none and one.
    same!(count, 11);
    let io = |handle| {
        let this = protocol(handle, &BLOCK_IO);
        let io = read::<BlockIo>(this);
        (this, io, read::<Media>(io.media))
    };
    let (_, data) = pool(2, 3 * 4096);
    let mut parts = 0;
    for &part in &found[..count] {
        let (this, of_part, media) = io(part);
        if media.partition == 0 {
            continue;
        }
        parts += 1;
        // The last node but the end tells where the partition is.
        let path = protocol(part, &DEVICE_PATH);
        let mut node = path;
        while read::<[u8; 2]>(node) != [4, 1] {
            node += u64::from(read::<u16>(node + 2));
        }
        same!(read::<u16>(node + 2), 42);
        let (first, blocks): (u64, u64) = (read(node + 8), read(node + 16));
        same!(blocks, media.last_block + 1);
        // The disk is the one whose path begins the same way. If there is none, this is handle 0.
        let disk = found[..count].iter().find(|&&disk| {
            let whole = protocol(disk, &DEVICE_PATH);
            let same = |i| read::<u8>(whole + i) == read::<u8>(path + i);
            io(disk).2.partition == 0 && (0..node - path).all(same)
        });
        let (disk, of_disk, about) = io(disk.copied().unwrap_or(0));
        let size = u64::from(media.block_size);
        same!((size, media.id), (u64::from(about.block_size), about.id));
        for at in [0, blocks - 1] {
            same!(ask!(of_part, read(this, 0, at, size, data)), DONE);
            let from = data + size;
            same!(ask!(of_disk, read(disk, 0, first + at, size, from)), DONE);
            let equal = |i| read::<u64>(data + i) == read::<u64>(from + i);
            same!((0..size).step_by(8).all(equal), true);
        }
        same!(ask!(of_part, read(this, 0, blocks, size, data)), BAD);
        same!(
            ask!(of_part, read(this, 0, blocks - 1, 2 * size, data)),
            BAD
        );
        same!(ask!(of_part, write(this, 0, blocks, size, data)), BAD);
        same!(ask!(of_part, read(this, 0, u64::MAX, size, data)), BAD);
        same!(ask!(of_part, flush(this)), DONE);
        same!(ask!(of_part, reset(this, 0)), DONE);
    }
    same!(parts, 7);
    same!(call!(free_pool(data)), DONE);
}

/// What the file system says of itself.
fn volume(system: Address) {
    let root = Opened::root(system);
    let (_, data) = pool(2, ROOM);
    // The label has nine characters, and what comes before it 36 bytes.
    same!(
        root.info(&FILE_SYSTEM_INFO, 55, data),
        (Status::BUFFER_TOO_SMALL, 56)
    );
    write(data + 56, 0x5a_u8);
    same!(root.info(&FILE_SYSTEM_INFO, 56, data), (DONE, 56));
    same!(read::<u8>(data + 56), 0x5a);
    same!((read::<u64>(data), read::<u8>(data + 8)), (56, 1));
    let (whole, unused, block): (u64, u64, u32) =
        (read(data + 16), read(data + 24), read(data + 32));
    same!(
        (unused, whole % u64::from(block), whole > 2_000_000),
        (0, 0, true)
    );
    same!(says(data + 36, "LEAN BOOT"), true);
    same!(root.info(&VOLUME_LABEL, ROOM, data), (DONE, 20));
    same!(says(data, "LEAN BOOT"), true);
    same!(
        root.info(&VOLUME_LABEL, 19, data),
        (Status::BUFFER_TOO_SMALL, 20)
    );
    same!(root.info(&VOLUME_LABEL, ROOM, NOWHERE).0, BAD);
    same!(root.info(&A, ROOM, data).0, Status::UNSUPPORTED);
    // The root has no name.
    same!(root.info(&FILE_INFO, ROOM, data), (DONE, 82));
    let info = read::<FileInfo>(data);
    same!((info.size, info.file_size, info.attributes), (82, 0, 0x10));
    same!(read::<u16>(data + 80), 0);
    root.close();
    same!(call!(free_pool(data)), DONE);
}

/// What directories list.
fn listings(system: Address) {
    let root = Opened::root(system);
    let (_, data) = pool(2, ROOM);
    let names = ["EFI", PIECES, ODD, "EMPTY.TXT", "A folder", "many"];
    for _ in 0..2 {
        for name in names {
            let size = 82 + 2 * name.encode_utf16().count() as u64;
            // Without room for all of it, the entry is there again next time.
            same!(root.read(size - 1, data), (Status::BUFFER_TOO_SMALL, size));
            same!(root.read(size, NOWHERE).0, BAD);
            same!(root.read(size, data), (DONE, size));
            same!(
                (read::<FileInfo>(data).size, says(data + 80, name)),
                (size, true)
            );
        }
        same!(root.read(ROOM, data), (DONE, 0));
        same!(root.read(0, data), (DONE, 0));
        same!(root.go(0), DONE);
    }
    same!(root.go(1), Status::UNSUPPORTED);
    same!(root.go(u64::MAX), Status::UNSUPPORTED);
    let place = at(&0_u64);
    same!(
        ask!(root.calls(), get_position(root.0, place)),
        Status::UNSUPPORTED
    );
    let many = root.open("many");
    // First the directory itself and the one above it, as on EDK II.
    for name in [".", ".."] {
        same!(
            (many.read(ROOM, data).0, says(data + 80, name)),
            (DONE, true)
        );
    }
    for i in 0..MANY {
        let digits = if i < 10 {
            1
        } else if i < 100 {
            2
        } else {
            3
        };
        let size = 82 + 2 * (33 + digits);
        let found = many.read(ROOM, data);
        let info = read::<FileInfo>(data);
        let ends = says(data + 80 + 2 * (5 + digits), " with a rather long name.txt");
        if (found, info.file_size, ends) != ((DONE, size), digits, true) {
            same!(
                (i, found, info.file_size, ends),
                (i, (DONE, size), digits, true)
            );
        }
    }
    same!(many.read(ROOM, data), (DONE, 0));
    many.close();
    root.close();
    same!(call!(free_pool(data)), DONE);
}

/// What files hold.
fn contents(system: Address, options: &Options) {
    let root = Opened::root(system);
    let (_, data) = pool(2, options.length.max(PIECES_SIZE) + 2);
    let file = root.open(PIECES);
    let holds =
        |from: u64, count: u64, to| (0..count).all(|i| read::<u8>(to + i) == piece(from + i));
    same!(file.info(&FILE_INFO, ROOM, data).0, DONE);
    let info = read::<FileInfo>(data);
    same!((info.file_size, info.attributes), (PIECES_SIZE, 0x20));
    same!(info.physical_size >= PIECES_SIZE, true);
    same!((info.written, info.created), (WRITTEN, WRITTEN));
    // FAT keeps only the date of the last read.
    let midnight = Time {
        hour: 0,
        minute: 0,
        second: 0,
        ..WRITTEN
    };
    same!(info.read, midnight);
    same!(says(data + 80, PIECES), true);
    // All of it, more than there is, to an address that is odd.
    write(data + 1 + PIECES_SIZE, 0x5a_u8);
    same!(file.read(PIECES_SIZE + 1, data + 1), (DONE, PIECES_SIZE));
    same!(holds(0, PIECES_SIZE, data + 1), true);
    same!(read::<u8>(data + 1 + PIECES_SIZE), 0x5a);
    same!(
        (file.position(), file.read(1, data)),
        (PIECES_SIZE, (DONE, 0))
    );
    // In parts of a size that fits nothing, forwards.
    same!(file.go(0), DONE);
    let (mut position, mut good) = (0, true);
    loop {
        let (status, count) = file.read(7919, data);
        good &= status == DONE && holds(position, count, data);
        if count == 0 {
            break;
        }
        position += count;
    }
    same!((position, good), (PIECES_SIZE, true));
    // Here and there, backwards too.
    for (from, count) in [
        (199_000, 1003),
        (4095, 2),
        (0, 1),
        (512, 512),
        (511, 514),
        (100_000, 65_536),
        (99_999, 1),
        (200_002, 1),
        (8192, 4096),
    ] {
        same!(file.go(from), DONE);
        write(data + count, 0x5a_u8);
        same!(file.read(count, data), (DONE, count));
        same!(
            (holds(from, count, data), read::<u8>(data + count)),
            (true, 0x5a)
        );
        same!(file.position(), from + count);
    }
    same!((file.go(u64::MAX), file.position()), (DONE, PIECES_SIZE));
    same!(
        (file.go(PIECES_SIZE + 1), file.read(1, data).0),
        (DONE, Status::DEVICE_ERROR)
    );
    same!(
        (file.go(3), file.read(0, 0), file.position()),
        (DONE, (DONE, 0), 3)
    );
    // A place that is no memory does not change the position.
    same!(
        (file.read(5, NOWHERE).0, file.read(5, 0).0, file.position()),
        (BAD, BAD, 3)
    );
    // Two that are open know nothing of each other.
    let other = root.open(PIECES);
    same!(
        (other.position(), other.read(9, data), file.position()),
        (0, (DONE, 9), 3)
    );
    other.close();
    file.close();
    let empty = root.open("empty.txt");
    same!((empty.read(9, data), empty.position()), ((DONE, 0), 0));
    empty.close();
    let program = root.open("EFI\\BOOT\\BOOTAA64.EFI");
    same!(program.read(u64::MAX, data), (DONE, options.length));
    let equal = |i| read::<u8>(data + i) == read::<u8>(options.file + i);
    same!((0..options.length).all(equal), true);
    program.close();
    root.close();
    same!(call!(free_pool(data)), DONE);
}

/// The ways to name a file.
fn paths(system: Address) {
    let root = Opened::root(system);
    let (_, data) = pool(2, ROOM);
    let deeper = root.open("A folder\\Deeper");
    let name = |file: Opened, name| {
        same!(
            (file.info(&FILE_INFO, ROOM, data).0, says(data + 80, name)),
            (DONE, true)
        );
        file.close();
    };
    for (from, path, found) in [
        (root, "\\a FOLDER\\deeper\\STILL.txt", "still.txt"),
        (deeper, "still.txt", "still.txt"),
        (deeper, ".\\.\\still.txt", "still.txt"),
        (deeper, "..\\..\\EMPTY.TXT", "EMPTY.TXT"),
        (deeper, "\\EFI\\\\BOOT\\", "BOOT"),
        (deeper, "..", "A folder"),
        (deeper, "\\", ""),
        (deeper, "..\\..", ""),
        (root, ".", ""),
        // The letters outside ASCII have capitals too.
        (root, "üNÏCODE ✓ NAME.TXT", ODD),
        (root, "LONG~3.TXT", ODD),
        (
            root,
            "many\\File 149 with a rather long name.txt",
            "File 149 with a rather long name.txt",
        ),
    ] {
        name(from.open(path), found);
    }
    for (path, said) in [
        ("still", MISSING),
        ("still.txt\\", MISSING),
        ("still.txt\\more", MISSING),
        ("no\\still.txt", MISSING),
        ("DELETED.TXT", MISSING),
        ("LEAN BOOT", MISSING),
        ("still.txt ✓", MISSING),
        ("..\\..\\..", BAD),
        ("", BAD),
    ] {
        same!(deeper.try_open(path, File::READ).0, said);
    }
    let long = [u16::from(b'x'); 300];
    let mut found = 0_u64;
    let place = at(&raw mut found);
    same!(
        ask!(root.calls(), open(root.0, place, at(&long), 1, 0)),
        BAD
    );
    deeper.close();
    root.close();
    same!(call!(free_pool(data)), DONE);
}

/// Calls that are wrong, and those that would change a file.
fn refusals(system: Address) {
    let volume = read::<FileSystem>(system);
    let mut place = 0_u64;
    let place = at(&raw mut place);
    for (this, to) in [(0, place), (place, place), (system, 0), (system, NOWHERE)] {
        same!(ask!(volume, open_volume(this, to)), BAD);
    }
    let root = Opened::root(system);
    let file = root.open(PIECES);
    let calls = file.calls();
    same!((volume.revision, calls.revision), (0x1_0000, 0x1_0000));
    let name = at(&text::<20>("EMPTY.TXT"));
    for (this, to, name, mode) in [
        (0, place, name, 1),
        (system, place, name, 1),
        (root.0, 0, name, 1),
        (root.0, NOWHERE, name, 1),
        (root.0, place, 0, 1),
        (root.0, place, NOWHERE, 1),
        (root.0, place, name, 0),
        (root.0, place, name, 2),
        (root.0, place, name, File::CREATE | 1),
        (root.0, place, name, 5),
    ] {
        same!(ask!(calls, open(this, to, name, mode, 0)), BAD);
    }
    let protected = Status::WRITE_PROTECTED;
    same!(root.try_open("EMPTY.TXT", 3).0, protected);
    same!(root.try_open("NEW.TXT", 3 | File::CREATE).0, protected);
    let size = at(&5_u64);
    same!(ask!(calls, write(file.0, size, size)), protected);
    same!(ask!(calls, write(root.0, size, size)), Status::UNSUPPORTED);
    same!(ask!(calls, flush(file.0)), protected);
    same!(
        ask!(calls, set_info(file.0, at(&FILE_INFO), 5, size)),
        protected
    );
    same!(
        ask!(calls, set_info(file.0, at(&A), 5, size)),
        Status::UNSUPPORTED
    );
    same!(ask!(calls, set_info(file.0, 0, 5, size)), BAD);
    for bad in [0, NOWHERE] {
        same!(ask!(calls, read(file.0, bad, place)), BAD);
        same!(ask!(calls, read(bad, size, place)), BAD);
        same!(ask!(calls, get_position(file.0, bad)), BAD);
        same!(ask!(calls, get_info(file.0, bad, size, place)), BAD);
        same!(
            ask!(calls, get_info(file.0, at(&FILE_INFO), bad, place)),
            BAD
        );
        same!(ask!(calls, set_position(bad, 0)), BAD);
        same!(ask!(calls, write(bad, size, size)), BAD);
        same!(ask!(calls, flush(bad)), BAD);
        same!(ask!(calls, close(bad)), BAD);
        same!(ask!(calls, delete(bad)), BAD);
    }
    // It is closed, but not deleted.
    same!(ask!(calls, delete(file.0)), Status::WARN_DELETE_FAILURE);
    same!(ask!(calls, close(file.0)), BAD);
    root.open(PIECES).close();
    root.close();
    same!(ask!(calls, close(root.0)), BAD);
}

/// Puts the path of a file after that of its device, in new memory.
fn path_of(device: Handle, name: &str) -> Address {
    let (tools, _) = handles(&PATH_UTILITIES);
    let tools = read::<PathUtilities>(protocol(tools[0], &PATH_UTILITIES));
    let units = name.encode_utf16().count() as u16 + 1;
    let node = ask!(tools, create_node(4, 4, 4 + 2 * units));
    call!(copy_mem(
        node + 4,
        at(&text::<60>(name)),
        u64::from(2 * units)
    ));
    let path = ask!(tools, append_node(protocol(device, &DEVICE_PATH), node));
    same!(call!(free_pool(node)), DONE);
    path
}

/// Loads what a path names.
fn load(path: Address, boot_policy: u8) -> (Status, Handle) {
    let mut image = 0;
    let place = at(&raw mut image);
    let status = call!(load_image(boot_policy, handle(), path, 0, 0, place));
    (status, image)
}

/// Loads this program from a file, starts it, and hears from it.
fn program(device: Handle, options: &Options) {
    let path = path_of(device, "\\EFI\\BOOT\\BOOTAA64.EFI");
    let (status, image) = load(path, 1);
    same!(status, DONE);
    let own = read::<LoadedImage>(about(image));
    same!((own.device, own.parent), (device, handle()));
    same!(read::<[u8; 2]>(own.file_path), [4, 4]);
    same!(says(own.file_path + 4, "\\EFI\\BOOT\\BOOTAA64.EFI"), true);
    let part = Options {
        part: child::EXITS,
        ..*options
    };
    let (status, size, data) = start(image, &part);
    same!((status, size, call!(free_pool(data))), (ABORTED, 10, DONE));
    same!(call!(free_pool(path)), DONE);
    for (name, said) in [
        ("\\EFI\\BOOT\\BOOTX64.EFI", MISSING),
        ("\\EFI\\BOOT", MISSING),
        ("..", MISSING),
        (PIECES, Status::UNSUPPORTED),
        (ODD, Status::UNSUPPORTED),
    ] {
        let path = path_of(device, name);
        same!(load(path, 0).0, said);
        same!(call!(free_pool(path)), DONE);
    }
}

/// So many files can be open, and no more.
fn limit(system: Address) {
    let before = free();
    let root = Opened::root(system);
    let mut open = [root; 64];
    for (i, open) in open.iter_mut().enumerate().skip(1) {
        *open = root.open(if i % 2 == 0 { ODD } else { "A folder" });
    }
    same!(root.try_open(ODD, 1).0, Status::OUT_OF_RESOURCES);
    let mut place = 0_u64;
    let volume = read::<FileSystem>(system);
    let status = ask!(volume, open_volume(system, at(&raw mut place)));
    same!((status, place), (Status::OUT_OF_RESOURCES, 0));
    open.into_iter().for_each(Opened::close);
    same!(free(), before);
}

/// What is written to a disk is what its files hold from then on, however it was written.
fn changes(systems: &[Handle]) {
    let (_, data) = pool(2, 4096);
    for &handle in systems {
        let this = protocol(handle, &BLOCK_IO);
        let io = read::<BlockIo>(this);
        let media = read::<Media>(io.media);
        let size = u64::from(media.block_size);
        let root = Opened::root(protocol(handle, &FILE_SYSTEM));
        let file = root.open(ODD);
        same!(
            (file.read(5, data), read::<[u8; 5]>(data)),
            ((DONE, 5), *b"hello")
        );
        // Where that is.
        let starts = |&block: &u64| {
            let status = ask!(io, read(this, 0, block, size, data));
            status == DONE && read::<[u8; 6]>(data) == *b"hello\0"
        };
        let block = (0..=media.last_block).find(starts).unwrap_or(u64::MAX);
        for new in [*b"jello", *b"hello"] {
            write(data, new);
            same!(ask!(io, write(this, 0, block, size, data)), DONE);
            write(data, [0_u8; 5]);
            same!((file.go(0), file.read(5, data)), (DONE, (DONE, 5)));
            same!(read::<[u8; 5]>(data), new);
        }
        file.close();
        root.close();
    }
    same!(call!(free_pool(data)), DONE);
}

/// All disks are looked at again after the damage, and a second time, which changes nothing.
fn again() {
    let (_, data) = pool(2, PART + 1);
    let (_, block) = pool(2, 4096);
    let look = || {
        let (found, count) = handles(&BLOCK_IO);
        for &disk in &found[..count] {
            // One that went with the partitions of another disk has no protocol.
            let this = protocol(disk, &BLOCK_IO);
            if this == 0 {
                continue;
            }
            let io = read::<BlockIo>(this);
            let media = read::<Media>(io.media);
            if media.partition == 0 {
                let size = u64::from(media.block_size);
                same!(ask!(io, read(this, 0, 0, size, block)), DONE);
                write_first(disk, block);
                flush(disk);
            }
        }
        (handles(&BLOCK_IO), handles(&FILE_SYSTEM), free())
    };
    let first = look();
    same!(look() == first, true);
    let (systems, count) = first.1;
    for &handle in &systems[..count] {
        let system = protocol(handle, &FILE_SYSTEM);
        let mut root = 0;
        let volume = read::<FileSystem>(system);
        if ask!(volume, open_volume(system, at(&raw mut root))) == DONE {
            walk(Opened(root), data, 2);
            Opened(root).close();
        }
    }
    for memory in [data, block] {
        same!(call!(free_pool(memory)), DONE);
    }
}

/// A disk that fails at the first read after a write, and once more at the start of a new
/// partition, loses nothing by it.
pub(crate) fn failing() -> Status {
    let (disk, part) = classic();
    let there = || (handles(&BLOCK_IO).1, handles(&FILE_SYSTEM).1);
    let before = there();
    same!((before, part != 0), ((3, 2), true));
    let (_, kept) = pool(2, 512);
    let this = protocol(disk, &BLOCK_IO);
    same!(
        ask!(read::<BlockIo>(this), read(this, 0, 0, 512, kept)),
        DONE
    );
    same!(drop_fourth(), DONE);
    flush(disk);
    same!((there(), classic().1), (before, part));
    // The next time, the firmware sees what is written.
    flush(disk);
    same!((there(), classic().1), ((2, 1), 0));
    // The partition comes first, and its file system once the disk answers again.
    write_first(disk, kept);
    flush(disk);
    same!(there(), (3, 1));
    flush(disk);
    same!(there(), (3, 2));
    same!(call!(free_pool(kept)), DONE);
    conclude("a failing disk")
}

/// The disk with an MBR and its fourth partition, or 0 if that is not there.
fn classic() -> (Handle, Handle) {
    let (found, count) = handles(&BLOCK_IO);
    let whole = |handle| {
        let io = read::<BlockIo>(protocol(handle, &BLOCK_IO));
        read::<Media>(io.media).partition == 0
    };
    // The path of a disk is 28 bytes and the end. A partition's goes on with its number.
    let path = |handle| protocol(handle, &DEVICE_PATH);
    let numbered = |handle, number: u32| {
        !whole(handle) && (read(path(handle) + 32), read(path(handle) + 68)) == (number, 1_u8)
    };
    let find = |wanted: &dyn Fn(Handle) -> bool| {
        let found = found[..count]
            .iter()
            .copied()
            .find(|&handle| wanted(handle));
        found.unwrap_or(0)
    };
    let first = find(&|handle| numbered(handle, 1));
    let base = |handle| read::<u64>(path(handle) + 20);
    let disk = find(&|handle| whole(handle) && base(handle) == base(first));
    (disk, find(&|handle| numbered(handle, 4)))
}

/// Writes the first block of a disk or a partition.
fn write_first(of: Handle, data: Address) {
    let this = protocol(of, &BLOCK_IO);
    let io = read::<BlockIo>(this);
    let size = u64::from(read::<Media>(io.media).block_size);
    same!(ask!(io, write(this, 0, 0, size, data)), DONE);
}

/// Has the firmware say that all is written.
fn flush(of: Handle) {
    let this = protocol(of, &BLOCK_IO);
    same!(ask!(read::<BlockIo>(this), flush(this)), DONE);
}

/// Takes the fourth partition out of the table of the disk with an MBR.
pub(crate) fn drop_fourth() -> Status {
    let (disk, _) = classic();
    let (_, data) = pool(2, 512);
    let this = protocol(disk, &BLOCK_IO);
    same!(
        ask!(read::<BlockIo>(this), read(this, 0, 0, 512, data)),
        DONE
    );
    write(data + 446 + 48, [0_u8; 16]);
    write_first(disk, data);
    call!(free_pool(data))
}

/// Partitions and file systems come and go as programs write to a disk.
fn tables(options: &Options) {
    let there = || (handles(&BLOCK_IO).1, handles(&FILE_SYSTEM).1);
    let (disk, part) = classic();
    let (before, first) = (handles(&BLOCK_IO), handles(&FILE_SYSTEM).0[0]);
    let (_, kept) = pool(2, 4096);
    let (_, data) = pool(2, 4096);
    let this = protocol(disk, &BLOCK_IO);
    same!(
        ask!(read::<BlockIo>(this), read(this, 0, 0, 512, kept)),
        DONE
    );
    let root = Opened::root(protocol(part, &FILE_SYSTEM));
    let (calls, gone) = (root.calls(), protocol(part, &BLOCK_IO));
    let block = read::<BlockIo>(gone);

    // Nothing happens before the program says that it is done.
    same!(drop_fourth(), DONE);
    same!(there(), (11, 7));
    flush(disk);
    same!((there(), classic()), ((10, 6), (disk, 0)));
    same!(protocol(part, &BLOCK_IO), 0);
    // What was open can only be closed.
    let changed = Status::MEDIA_CHANGED;
    same!(root.read(ROOM, data).0, changed);
    same!(root.try_open("EFI", 1).0, changed);
    same!(root.info(&FILE_INFO, ROOM, data).0, changed);
    same!(ask!(calls, get_position(root.0, data)), changed);
    same!(ask!(calls, set_position(root.0, 0)), changed);
    same!(ask!(calls, write(root.0, data, data)), changed);
    same!(
        ask!(calls, set_info(root.0, at(&FILE_INFO), 5, data)),
        changed
    );
    same!(ask!(calls, flush(root.0)), changed);
    same!(ask!(calls, close(root.0)), DONE);
    same!(ask!(block, read(gone, 0, 0, 512, data)), BAD);
    // It comes back with a new handle, and the others have kept theirs.
    write_first(disk, kept);
    same!(call!(connect_controller(disk, 0, 0, 0)), MISSING);
    let (_, again) = classic();
    same!((there(), again != 0 && again != part), ((11, 7), true));
    let after = handles(&BLOCK_IO);
    let stayed = before.0[..11].iter().filter(|&h| after.0.contains(h));
    same!((stayed.count(), handles(&FILE_SYSTEM).0[0]), (10, first));
    let root = Opened::root(protocol(again, &FILE_SYSTEM));
    root.open(PIECES).close();
    root.close();

    // One that somebody holds on to stays until they let go.
    let mut place = 0_u64;
    let place = at(&raw mut place);
    let status = call!(open_protocol(
        again,
        at(&BLOCK_IO),
        place,
        handle(),
        0,
        0x20
    ));
    same!(status, DONE);
    same!(drop_fourth(), DONE);
    flush(disk);
    same!((there(), classic().1), ((11, 7), again));
    let status = call!(close_protocol(again, at(&BLOCK_IO), handle(), 0));
    same!(status, DONE);
    flush(disk);
    same!(there(), (10, 6));
    write_first(disk, kept);
    flush(disk);
    same!(there(), (11, 7));

    // A program that ends has said enough.
    let mut image = 0;
    let (file, length) = (options.file, options.length);
    let place = at(&raw mut image);
    same!(call!(load_image(0, handle(), 0, file, length, place)), DONE);
    let part = Options {
        part: child::REWRITES,
        ..*options
    };
    same!(start(image, &part).0, DONE);
    same!(there(), (10, 6));
    write_first(disk, kept);
    flush(disk);
    same!(there(), (11, 7));

    // A partition that gets another first block has another file system, or none.
    let (_, part) = classic();
    let this = protocol(part, &BLOCK_IO);
    same!(
        ask!(read::<BlockIo>(this), read(this, 0, 0, 512, data)),
        DONE
    );
    let old: [u8; 512] = read(data);
    write(data + 510, 0_u16);
    write_first(part, data);
    flush(part);
    same!((there(), classic().1), ((11, 6), part));
    write(data, old);
    write_first(part, data);
    flush(part);
    same!(
        (there(), protocol(part, &FILE_SYSTEM) != 0),
        ((11, 7), true)
    );
    // The same block again changes nothing.
    let now = protocol(part, &FILE_SYSTEM);
    write_first(part, data);
    flush(part);
    same!((there(), protocol(part, &FILE_SYSTEM)), ((11, 7), now));

    // A disk that is one volume gets a table, and loses it again.
    let (found, count) = handles(&FILE_SYSTEM);
    let of = |handle| {
        let io = read::<BlockIo>(protocol(handle, &BLOCK_IO));
        read::<Media>(io.media)
    };
    let whole = found[..count]
        .iter()
        .copied()
        .find(|&h| of(h).partition == 0);
    let whole = whole.unwrap_or(0);
    let this = protocol(whole, &BLOCK_IO);
    let io = read::<BlockIo>(this);
    same!(ask!(io, read(this, 0, 0, 4096, data)), DONE);
    let mut table = [0_u8; 4096];
    // One partition of 10 blocks at block 100.
    table[446 + 4] = 0x83;
    table[446 + 8] = 100;
    table[446 + 12] = 10;
    table[510..512].copy_from_slice(&[0x55, 0xaa]);
    write_first(whole, at(&table));
    flush(whole);
    same!((there(), protocol(whole, &FILE_SYSTEM)), ((12, 6), 0));
    write_first(whole, data);
    flush(whole);
    same!(
        (there(), protocol(whole, &FILE_SYSTEM) != 0),
        ((11, 7), true)
    );
    for block in [kept, data] {
        same!(call!(free_pool(block)), DONE);
    }
}

/// What the functions below give, and how often they were asked: where the file is, its size,
/// and the calls to load for a boot option, and otherwise.
static GIVEN: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];

/// `EFI_LOAD_FILE_PROTOCOL` of this program.
unsafe extern "efiapi" fn give(
    _this: Address,
    path: Address,
    boot_policy: u8,
    size: Address,
    data: Address,
) -> Status {
    GIVEN[if boot_policy == 0 { 3 } else { 2 }].fetch_add(1, Relaxed);
    let (file, length) = (GIVEN[0].load(Relaxed), GIVEN[1].load(Relaxed));
    let room: u64 = read(size);
    if read::<[u8; 2]>(path) != [0x7f, 0xff] {
        return MISSING;
    }
    write(size, length);
    if data == 0 || room < length {
        return Status::BUFFER_TOO_SMALL;
    }
    call!(copy_mem(data, file, length));
    DONE
}

/// A program can be loaded from where only a program can read.
fn loader(options: &Options) {
    let asked = || (GIVEN[2].swap(0, Relaxed), GIVEN[3].swap(0, Relaxed));
    GIVEN[0].store(options.file, Relaxed);
    GIVEN[1].store(options.length, Relaxed);
    // A node of a vendor's hardware, and the end.
    let mut path = [0_u8; 24];
    path[..5].copy_from_slice(&[1, 4, 20, 0, 0xab]);
    path[20..].copy_from_slice(&[0x7f, 0xff, 4, 0]);
    let function = at(give as LoadFile as *const ());
    let (status, device) = install(0, &DEVICE_PATH, at(&path));
    same!(status, DONE);
    for (guid, for_boot, wanted) in [
        (&LOAD_FILE, (2, 0), (0, 2)),
        // The second protocol is not for boot options.
        (&LOAD_FILE_2, (0, 0), (0, 2)),
    ] {
        same!(install(device, guid, at(&function)).0, DONE);
        for (boot_policy, calls) in [(1, for_boot), (0, wanted)] {
            let (status, image) = load(at(&path), boot_policy);
            same!(
                (status, asked()),
                (if calls == (0, 0) { MISSING } else { DONE }, calls)
            );
            if status == DONE {
                same!(read::<LoadedImage>(about(image)).device, device);
                same!(call!(unload_image(image)), DONE);
            }
        }
        same!(uninstall(device, guid, at(&function)), DONE);
    }
    // A function that is not code is not called.
    same!(install(device, &LOAD_FILE, at(&NOWHERE)).0, DONE);
    same!(load(at(&path), 1).0, MISSING);
    same!(uninstall(device, &LOAD_FILE, at(&NOWHERE)), DONE);
    same!(uninstall(device, &DEVICE_PATH, at(&path)), DONE);
}

fn collation() {
    let (found, count) = handles(&COLLATION);
    same!(count, 1);
    let this = protocol(found[0], &COLLATION);
    let order = read::<Collation>(this);
    same!(read::<[u8; 3]>(order.languages), *b"en\0");
    for (first, second, sign) in [
        ("boot", "BOOT", 0),
        ("boot", "boots", -1),
        ("Ö", "ö", 0),
        ("b", "A", 1),
        ("", "", 0),
    ] {
        let (first, second) = (text::<20>(first), text::<20>(second));
        same!(
            ask!(order, compare(this, at(&first), at(&second))).signum(),
            sign
        );
    }
    for (name, pattern, wanted) in [
        ("bootaa64.efi", "*.EFI", 1),
        ("bootaa64.efi", "boot??64.[a-f]f?", 1),
        ("bootaa64.efi", "*.efi?", 0),
        ("x", "[a-c]", 0),
        ("", "*", 1),
    ] {
        let (name, pattern) = (text::<20>(name), text::<20>(pattern));
        same!(ask!(order, matches(this, at(&name), at(&pattern))), wanted);
    }
    let mut name = text::<20>("Grüße 12 Á.Txt");
    let place = at(name.as_mut_ptr());
    ask!(order, upper(this, place));
    same!(says(place, "GRÜßE 12 Á.TXT"), true);
    ask!(order, lower(this, place));
    same!(says(place, "grüße 12 á.txt"), true);
    let mut short = [0x5a_u8; 12];
    let to = at(short.as_mut_ptr());
    same!(
        ask!(order, to_fat(this, at(&text::<20>("a b+c.txt")), 8, to)),
        1
    );
    same!(read::<[u8; 9]>(to), *b"AB_CTXTZZ");
    same!(
        ask!(order, to_fat(this, at(&text::<20>("shimaa64.efi")), 8, to)),
        0
    );
    same!(read::<[u8; 9]>(to), *b"SHIMAA64Z");
    ask!(order, from_fat(this, 4, to, place));
    same!(says(place, "SHIM"), true);
    // Nothing happens, and the answer is 0.
    for bad in [0, NOWHERE] {
        same!(ask!(order, compare(this, bad, place)), 0);
        same!(ask!(order, matches(this, place, bad)), 0);
        same!(ask!(order, to_fat(this, bad, 8, to)), 0);
        ask!(order, upper(this, bad));
        ask!(order, lower(this, bad));
        ask!(order, from_fat(this, 4, bad, place));
        ask!(order, from_fat(this, 4, to, bad));
    }
    same!(says(place, "SHIM"), true);
}

/// Random numbers from a fixed seed, by the method called xorshift.
struct Numbers(u64);

impl Numbers {
    fn next(&mut self, below: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % below
    }
}

/// How much of a file is read at a time.
const PART: u64 = 5001;

/// Opens and reads everything below a directory, some levels deep. What a damaged disk holds may
/// be anything, so all that counts is that each call ends, with a status that fits, and that
/// no more is written than there is room for. Gives how many files and directories there were.
fn walk(directory: Opened, data: Address, depth: u32) -> u64 {
    let fits = [
        DONE,
        MISSING,
        Status::DEVICE_ERROR,
        Status::VOLUME_CORRUPTED,
        Status::OUT_OF_RESOURCES,
    ];
    let mut seen = 0;
    let mut name = [0_u16; (ROOM / 2) as usize];
    let to = at(name.as_mut_ptr());
    // A directory that names itself again and again has no end.
    for _ in 0..40 {
        let (status, size) = directory.read(ROOM - 2, to);
        if status != DONE || size == 0 {
            same!((status, size), (DONE, 0));
            break;
        }
        seen += 1;
        let is_directory = read::<FileInfo>(to).attributes & 0x10 != 0;
        // The directory itself is listed in it.
        if read::<u16>(to + 80) == u16::from(b'.') {
            continue;
        }
        let mut found = 0;
        let place = at(&raw mut found);
        let calls = directory.calls();
        let status = ask!(calls, open(directory.0, place, to + 80, 1, 0));
        same!(fits.contains(&status), true);
        if status != DONE {
            continue;
        }
        let file = Opened(found);
        if is_directory && depth > 0 {
            seen += walk(file, data, depth - 1);
        } else if !is_directory {
            // Less than most files have, and no multiple of a block.
            for from in [0, 4000, 65_000, u64::from(u32::MAX) - 9] {
                same!(file.go(from), DONE);
                write(data + PART, 0x5a_u8);
                let (status, size) = file.read(PART, data);
                same!((fits.contains(&status), size <= PART), (true, true));
                same!(read::<u8>(data + PART), 0x5a);
            }
        }
        file.close();
    }
    seen
}

/// Reads all file systems of disks that the host has damaged, and damages them further.
pub(crate) fn damaged() -> Status {
    let before = free_with_regions();
    let (_, data) = pool(2, PART + 1);
    let (_, kept) = pool(2, 4096);
    let (_, new) = pool(2, 4096);
    let (found, count) = handles(&FILE_SYSTEM);
    let mut numbers = Numbers(0x1234_5678_9abc_def1);
    let mut seen = 0;
    for &handle in &found[..count] {
        let system = protocol(handle, &FILE_SYSTEM);
        let volume = read::<FileSystem>(system);
        let this = protocol(handle, &BLOCK_IO);
        let io = read::<BlockIo>(this);
        let media = read::<Media>(io.media);
        let size = u64::from(media.block_size);
        for round in 0..25 {
            // The tables and the root are among the first blocks.
            let block = numbers.next((media.last_block + 1).min(160));
            same!(ask!(io, read(this, 0, block, size, kept)), DONE);
            call!(copy_mem(new, kept, size));
            // Some bits, or all of the block.
            let changes = if round % 5 == 4 {
                size
            } else {
                1 << (round % 5 * 2)
            };
            for _ in 0..changes {
                write(new + numbers.next(size), numbers.next(256) as u8);
            }
            same!(ask!(io, write(this, 0, block, size, new)), DONE);
            let mut root = 0;
            if ask!(volume, open_volume(system, at(&raw mut root))) == DONE {
                seen += walk(Opened(root), data, 2);
                Opened(root).close();
            }
            // Most of the damage stays.
            if round % 3 == 0 {
                same!(ask!(io, write(this, 0, block, size, kept)), DONE);
            }
        }
    }
    for block in [data, kept, new] {
        same!(call!(free_pool(block)), DONE);
    }
    same!((free(), seen > 0 || count == 0), (before, true));
    again();
    let _ = conclude("damaged disks");
    let _ = writeln!(
        Console,
        "{count} file systems, {seen} files and directories"
    );
    ABORTED
}

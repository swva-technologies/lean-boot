// SPDX-License-Identifier: MIT
//! Programs that a program loads, starts and unloads. All of them are this one again.

use lean_boot_uefi::protocols::{LOADED_IMAGE, LoadedImage};
use lean_boot_uefi::{Address, Handle, Status};

use crate::child;
use crate::drivers::{beside_driver, counts};
use crate::guest::{ABORTED, NOWHERE, Options, at, call, conclude, handle, read, same, write};
use crate::handles::{A, uninstall};
use crate::memory::{key, kind_of, map, pool};

const DONE: Status = Status::SUCCESS;
const BAD: Status = Status::INVALID_PARAMETER;

fn load(file: Address, length: u64) -> (Status, Handle) {
    let mut image = 0;
    let status = call!(load_image(0, handle(), 0, file, length, at(&raw mut image)));
    (status, image)
}

/// The place of an image's `EFI_LOADED_IMAGE_PROTOCOL`.
pub(crate) fn about(image: Handle) -> Address {
    let mut own = 0;
    same!(
        call!(handle_protocol(image, at(&LOADED_IMAGE), at(&raw mut own))),
        DONE
    );
    own
}

/// Starts an image as a part. Gives its status and what it gave `Exit`.
pub(crate) fn start(image: Handle, options: &Options) -> (Status, u64, Address) {
    let own = about(image);
    write(
        own,
        LoadedImage {
            options_size: 32,
            options: at(options),
            ..read(own)
        },
    );
    let (mut size, mut data) = (0, 0);
    let status = call!(start_image(image, at(&raw mut size), at(&raw mut data)));
    (status, size, data)
}

pub(crate) fn test(options: &Options) -> Status {
    let part = |part| Options { part, ..*options };
    let run = |which| {
        let (status, image) = load(options.file, options.length);
        same!(status, DONE);
        (image, start(image, &part(which)))
    };
    let is_there = |image| {
        let mut own = 0_u64;
        call!(handle_protocol(image, at(&LOADED_IMAGE), at(&raw mut own))) == DONE
    };
    // A program that returns goes.
    let (image, ended) = run(child::RETURNS);
    same!((ended, is_there(image)), ((DONE, 0, 0), false));
    // Without a place for the data, the one for its size does not count. The
    // program runs, and says that it has no options.
    let (_, image) = load(options.file, options.length);
    same!(call!(start_image(image, NOWHERE, 0)), Status::NOT_FOUND);
    // One that calls `Exit` from deep below, with its level raised, a timer that runs and an
    // event that is never closed.
    let (image, (status, size, data)) = run(child::EXITS);
    same!((status, size, is_there(image)), (ABORTED, 10, false));
    same!(read::<u16>(data), u16::from(b'b'));
    same!(call!(free_pool(data)), DONE);
    same!(call!(raise_tpl(4)), 4);
    same!(call!(stall(5000)), DONE);
    // Its request to hear of a protocol went with its event, so there is always room for one.
    for _ in 0..32 {
        let (_, (status, _, data)) = run(child::EXITS);
        same!((status, call!(free_pool(data))), (ABORTED, DONE));
    }
    // One that starts another one, which ends.
    same!(run(child::NESTS).1.0, DONE);

    // An image that is not started can be unloaded, or leave.
    let (_, image) = load(options.file, options.length);
    let base = read::<LoadedImage>(about(image)).base;
    same!(kind_of(base).0, Some(1));
    same!(call!(unload_image(image)), DONE);
    same!((kind_of(base).0, is_there(image)), (Some(7), false));
    same!(call!(unload_image(image)), BAD);
    let (_, image) = load(options.file, options.length);
    same!(call!(exit(image, DONE, 0, 0)), DONE);
    same!(is_there(image), false);
    same!(call!(exit(77, DONE, 0, 0)), BAD);
    // This program itself runs, and says of no function that can stop it.
    same!(call!(unload_image(handle())), Status::UNSUPPORTED);
    same!(call!(start_image(handle(), 0, 0)), BAD);
    same!(call!(start_image(77, 0, 0)), BAD);
    drivers(options);
    connects(options);
    files(options);
    full(options);
    conclude("programs")
}

/// A copy of the file, with some bytes of it changed.
pub(crate) struct Copy {
    pub(crate) file: Address,
    pub(crate) length: u64,
    /// Where its headers are.
    pub(crate) headers: Address,
}

impl Copy {
    pub(crate) fn new(options: &Options) -> Self {
        // It need not be aligned.
        let (_, block) = pool(2, options.length.saturating_add(1));
        let file = block.saturating_add(1);
        call!(copy_mem(file, options.file, options.length));
        let headers = file.saturating_add(u64::from(byte4(file.saturating_add(0x3c))));
        Self {
            file,
            length: options.length,
            headers,
        }
    }

    /// The status of loading the file as it is now, after changing bytes at an offset from its
    /// headers, which are then put back.
    pub(crate) fn with(&self, offset: u64, value: [u8; 2]) -> Status {
        let place = self.headers.saturating_add(offset);
        let old: [u8; 2] = read(place);
        write(place, value);
        let (status, image) = load(self.file, self.length);
        if status == DONE {
            same!(call!(unload_image(image)), DONE);
        }
        write(place, old);
        status
    }

    pub(crate) fn free(self) {
        same!(call!(free_pool(self.file.saturating_sub(1))), DONE);
    }
}

pub(crate) fn byte4(at: Address) -> u32 {
    u32::from_le_bytes(read(at))
}

/// Offsets from the headers: the machine, and the subsystem.
const MACHINE: u64 = 4;
const SUBSYSTEM: u64 = 0x5c;

/// Drivers stay when they return.
fn drivers(options: &Options) {
    let copy = Copy::new(options);
    write::<[u8; 2]>(copy.headers.saturating_add(SUBSYSTEM), [11, 0]);
    let part = |part| Options { part, ..*options };
    for (which, unloads) in [(child::RETURNS, false), (child::UNLOADS, true)] {
        let (status, image) = load(copy.file, copy.length);
        same!(status, DONE);
        let base = read::<LoadedImage>(about(image)).base;
        same!(kind_of(base).0, Some(3));
        same!(start(image, &part(which)).0, DONE);
        same!(call!(start_image(image, 0, 0)), BAD);
        let gone = if unloads { DONE } else { Status::UNSUPPORTED };
        same!(call!(unload_image(image)), gone);
        same!(kind_of(base).0, Some(if unloads { 7 } else { 3 }));
    }
    copy.free();
}

/// Drivers are connected to what a program has made or changed before it is said to have ended.
fn connects(options: &Options) {
    beside_driver(|_| {
        let before = counts();
        let (status, image) = load(options.file, options.length);
        same!(status, DONE);
        let part = Options {
            part: child::MAKES,
            ..*options
        };
        same!(start(image, &part).0, DONE);
        same!((counts().0 - before.0, counts().1), (2, before.1));
        // The driver lets go of both, the one it was told of last included.
        let mut handles = [0_u64; 4];
        let mut size = 32_u64;
        let found = call!(locate_handle(
            2,
            at(&A),
            0,
            at(&raw mut size),
            at(handles.as_mut_ptr())
        ));
        same!((found, size), (DONE, 16));
        same!(handles.contains(&handle()), true);
        for &handle in handles.iter().take(2) {
            same!(uninstall(handle, &A, child::MADE), DONE);
        }
    });
}

/// A program between pages of the same kind cannot go while the memory map has no room for the
/// two entries that this leaves. It is still there then, and can go later.
fn full(options: &Options) {
    let (status, image) = load(options.file, options.length);
    same!(status, DONE);
    let own: LoadedImage = read(about(image));
    let count = own.size / 4096;
    same!(call!(unload_image(image)), DONE);
    // The same pages again, with one more on each side.
    let mut around = 0_u64;
    let place = at(&raw mut around);
    same!(call!(allocate_pages(0, 1, count + 2, place)), DONE);
    let inside = around.saturating_add(4096);
    same!(call!(free_pages(inside, count)), DONE);
    let (status, image) = load(options.file, options.length);
    same!(
        (status, read::<LoadedImage>(about(image)).base),
        (DONE, inside)
    );
    // Each block has an entry of its own, and holds the address of the one before it.
    let mut last = 0;
    let refused = loop {
        let (status, block) = pool(2, 8);
        if status != DONE {
            break status;
        }
        write(block, last);
        last = block;
    };
    same!(refused, Status::OUT_OF_RESOURCES);
    same!(call!(unload_image(image)), Status::OUT_OF_RESOURCES);
    let mut own = 0_u64;
    let found = call!(handle_protocol(image, at(&LOADED_IMAGE), at(&raw mut own)));
    same!(found, DONE);
    same!(call!(start_image(image, 0, 0)), BAD);
    let mut good = true;
    while last != 0 {
        let before = read(last);
        good &= call!(free_pool(last)) == DONE;
        last = before;
    }
    same!(good, true);
    same!(call!(unload_image(image)), DONE);
    same!(call!(unload_image(image)), BAD);
    same!(kind_of(inside).0, Some(7));
    for page in [around, inside.saturating_add(count * 4096)] {
        same!(call!(free_pages(page, 1)), DONE);
    }
}

/// Files that are not programs, or not good ones.
fn files(options: &Options) {
    let (file, length) = (options.file, options.length);
    same!(load(0, 100).0, BAD);
    same!(load(NOWHERE, 100).0, BAD);
    same!(load(file, u64::MAX).0, BAD);
    same!(load(file, 0).0.is_error(), true);
    same!(load(at(&[0_u64; 16]), 128).0, Status::UNSUPPORTED);
    let mut image = 0_u64;
    let place = at(&raw mut image);
    for (parent, place) in [(0, place), (77, place), (handle(), 0), (handle(), NOWHERE)] {
        same!(call!(load_image(0, parent, 0, file, length, place)), BAD);
    }
    // A path that names no device.
    let path = [0x7f, 0xff, 4, 0_u8];
    same!(
        call!(load_image(0, handle(), at(&path), 0, 0, place)),
        Status::NOT_FOUND
    );
    // With both, the bytes count, and the path is kept.
    same!(
        call!(load_image(0, handle(), at(&path), file, length, place)),
        DONE
    );
    let own: LoadedImage = read(about(image));
    same!(read::<[u8; 4]>(own.file_path), path);
    same!(call!(unload_image(image)), DONE);
    same!(
        call!(load_image(0, handle(), NOWHERE, file, length, place)),
        BAD
    );

    let copy = Copy::new(options);
    same!(copy.with(MACHINE, [0x64, 0x86]), Status::UNSUPPORTED);
    same!(copy.with(SUBSYSTEM, [3, 0]).is_error(), true);
    // The first section is the code, whose flags come last of its 40 bytes. The top byte says
    // read, write and execute.
    let sections = u64::from(u16::from_le_bytes(read(copy.headers.saturating_add(20))));
    let flags = sections.saturating_add(24 + 38);
    let old: [u8; 2] = read(copy.headers.saturating_add(flags));
    same!(
        copy.with(flags, [old[0], old[1] | 0x80]),
        Status::LOAD_ERROR
    );
    same!(copy.with(flags, old), DONE);
    // Every length that is too short is refused, and none leaves anything behind.
    let before = free();
    for part in 0..64 {
        let length = length.saturating_mul(part) / 64;
        same!(load(copy.file, length).0.is_error(), true);
    }
    same!(free(), before);
    // As many as fit, and then no more.
    let mut images = [0; 32];
    let mut count = 0_usize;
    for image in &mut images {
        let (status, loaded) = load(file, length);
        if status != DONE {
            same!(status, Status::OUT_OF_RESOURCES);
            break;
        }
        *image = loaded;
        count += 1;
    }
    same!((8..32).contains(&count), true);
    for &image in images.iter().take(count) {
        same!(call!(unload_image(image)), DONE);
    }
    same!(free(), before);
    copy.free();
}

/// How many bytes are free: pages of the map, and room in the regions of small blocks.
pub(crate) fn free() -> u64 {
    fill_regions();
    let pages: u64 = map(|all| all.iter().filter(|d| d[0] == 7).map(|d| d[3]).sum()).0;
    pages * 4096 + room(2) + room(4)
}

/// Blocks that are held, each with the address of the one before it.
struct Held(Address);

impl Held {
    /// Takes one more, and says whether the map changed. `None` if there is none.
    fn take(&mut self, kind: u32, size: u64) -> Option<bool> {
        let before = key();
        let (status, block) = pool(kind, size);
        if status != DONE {
            return None;
        }
        write(block, self.0);
        self.0 = block;
        Some(key() != before)
    }

    /// Gives the last one back.
    fn drop_last(&mut self) {
        let last = self.0;
        self.0 = read(last);
        let _ = call!(free_pool(last));
    }
}

/// Has the firmware take every region that it may, since they stay. From then on a small block that
/// has no place in a region is a block of the map.
fn fill_regions() {
    let mut held = Held(0);
    // One region at least for the blocks of programs.
    if held.take(2, 1).is_some() {
        held.drop_last();
    }
    // A new region has room for the next block, and so two changes in a row are two blocks of the map.
    let mut changes = 0;
    while changes < 2 {
        match held.take(4, 4096) {
            Some(true) => changes += 1,
            Some(false) => changes = 0,
            None => break,
        }
    }
    while held.0 != 0 {
        held.drop_last();
    }
}

/// How many bytes the regions of a kind have left, by taking all of them. Large blocks come first, so that
/// small ones then find only the gaps between those of their own size.
fn room(kind: u32) -> u64 {
    let (mut held, mut bytes) = (Held(0), 0);
    for size in (1..=64).rev().map(|i| i * 64) {
        while let Some(changed) = held.take(kind, size) {
            if changed {
                held.drop_last();
                break;
            }
            bytes += size;
        }
    }
    while held.0 != 0 {
        held.drop_last();
    }
    bytes
}

// SPDX-License-Identifier: MIT
//! The boot manager (UEFI 2.11, chapter 3). It tries one thing after the other until one starts
//! a program that does not come back.
//!
//! What to try, and in which order, is for the core of `lean-boot-order` to say, and what an
//! option holds for that of `lean-boot-option`. Here their answers are carried out.

use core::fmt::Write;

use lean_boot::paths::{END_WHOLE, describe_all, split};
use lean_boot_memory::Kind;
use lean_boot_option::Refusal;
use lean_boot_order::{Attempt, attempt};
use lean_boot_runtime::services as variables;
use lean_boot_uefi::protocols::{DEVICE_PATH, LOADED_IMAGE, LoadedImage};
use lean_boot_uefi::{Address, Handle, Status};

use crate::filesystems::{PARTITIONS, SYSTEMS};
use crate::path_services::Copied;
use crate::protocols::{path_bytes, protocol};
use crate::registers::Console;
use crate::state::{State, with};
use crate::{images, kept, runtime, time};

/// How long a program has before the watchdog resets the machine, in seconds.
const PATIENCE: u64 = 300;
/// The program that every disk can have, as a node of a device path.
const FALLBACK: [u8; 50] = {
    let mut node = [0; 50];
    let name = variables::widen::<46>(br"\EFI\BOOT\BOOTAA64.EFI");
    // A file path among the media, and its length. The name ends with a 0.
    node[0] = 4;
    node[1] = 4;
    node[2] = 50;
    let mut i = 0;
    while i < 46 {
        #[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing)]
        {
            node[i + 4] = name[i];
            i += 1;
        }
    }
    node
};

/// Some bytes in memory of the firmware, and how many there are.
type Block = (Address, u64);

/// Copies a variable of UEFI's own into new memory. A block without bytes has the address 0.
fn copy(s: &mut State, name: &[u8]) -> Result<Block, Status> {
    let global = variables::vendor_of(variables::GLOBAL);
    let found = s.own.variables.find(global, name);
    let data = found.ok_or(Status::NOT_FOUND)?.data();
    let size = data.len() as u64;
    let at = s.memory.allocate_pool(Kind::BOOT_DATA, size)?;
    for (to, byte) in s.reach.bytes_mut(at, size)?.iter_mut().zip(data.iter()) {
        *to = byte;
    }
    Ok((at, size))
}

/// The bytes of a block.
fn bytes(s: &State, (at, size): Block) -> &[u8] {
    if at == 0 {
        &[]
    } else {
        s.reach.bytes(at, size).unwrap_or_default()
    }
}

/// Gives a block back.
fn free((at, _): Block) {
    if at != 0 {
        let _ = with(|s| s.memory.free_pool(at));
    }
}

/// Tries everything there is to try. It comes back when nothing is left.
pub(crate) fn run() {
    let name = |name| with(|s| copy(s, name)).unwrap_or((0, 0));
    let (mut next, order) = (name(variables::BOOT_NEXT), name(variables::BOOT_ORDER));
    if next.0 != 0 {
        // It counts once, whatever comes of it. If it cannot be taken off the disk, it would count at
        // every start, so then it does not count at all.
        let taken = with(|s| {
            kept::change(s, |s| {
                let global = variables::vendor_of(variables::GLOBAL);
                let name = variables::BOOT_NEXT;
                variables::write(&mut s.own.variables, global, name, 0, &[], false)
            })
        });
        if taken.is_err() {
            let _ = writeln!(Console, "BootNext is not followed");
            free(core::mem::take(&mut next));
        }
    }
    let mut failed = 0;
    while let Some(what) = with(|s| {
        let (next, order) = (bytes(s, next), bytes(s, order));
        // One without a file system is one more that fails.
        attempt(next, order, SYSTEMS as u64, failed)
    }) {
        match what {
            Attempt::Option(number) => option(number),
            Attempt::Fallback(place) => fallback(usize::try_from(place).unwrap_or(SYSTEMS)),
        }
        failed = failed.saturating_add(1);
    }
    free(next);
    free(order);
}

/// Tries a load option.
fn option(number: u16) {
    let mut name = [0; 16];
    let text = b"Boot".iter().copied().chain(digits(number));
    for (to, byte) in name.iter_mut().step_by(2).zip(text) {
        *to = byte;
    }
    let mut path = Copied::new();
    let read = with(|s| {
        let option = copy(s, &name).map_err(|_| "missing")?;
        let done = match lean_boot_option::read(bytes(s, option)) {
            Err(Refusal::Damaged) => Err("damaged"),
            Err(Refusal::Off) => Err("not active"),
            Ok(found) => {
                // The bytes for the program are the last ones.
                let size = found.data.len() as u64;
                let data = option.0.saturating_add(option.1.saturating_sub(size));
                let added = path.add(found.path);
                added.ok_or("too long").map(|()| (option, (data, size)))
            }
        };
        if done.is_err() {
            let _ = s.memory.free_pool(option.0);
        }
        done
    });
    let _ = match read {
        Err(why) => writeln!(Console, "boot option {number:04X} is {why}"),
        Ok(_) => writeln!(Console, "boot option {number:04X}"),
    };
    let Ok((option, data)) = read else {
        return;
    };
    let what = What {
        current: Some(number),
        data,
    };
    for i in 0..PARTITIONS {
        let Some(whole) = with(|s| expand(s, path.get(), i)) else {
            continue;
        };
        // A path that ends with a device stands for the program that every disk can have.
        let mut device = false;
        for system in 0..SYSTEMS {
            if let Some(file) = with(|s| fallback_of(s, system, Some(whole.get()))) {
                device = true;
                start(&file, &what);
            }
        }
        if !device {
            start(&whole, &what);
        }
    }
    free(option);
}

/// Tries the program that every disk can have, on one file system.
fn fallback(system: usize) {
    if let Some(file) = with(|s| fallback_of(s, system, None)) {
        let what = What {
            current: None,
            data: (0, 0),
        };
        start(&file, &what);
    }
}

/// The digits of a load option's name.
fn digits(number: u16) -> [u8; 4] {
    [12, 8, 4, 0].map(|shift| match number.wrapping_shr(shift).to_le_bytes() {
        [byte, _] if byte & 15 < 10 => (byte & 15).wrapping_add(b'0'),
        [byte, _] => (byte & 15).wrapping_add(b'A' - 10),
    })
}

/// A path without the node that ends it.
fn open(path: &[u8]) -> &[u8] {
    path.strip_suffix(&END_WHOLE).unwrap_or_default()
}

/// The device path of a handle, without its end.
fn path_of(s: &mut State, handle: Handle) -> Option<&[u8]> {
    let path = s.handles.find(handle, protocol(DEVICE_PATH)).ok()?;
    path_bytes(&s.reach, path).ok().map(open)
}

/// One of the whole paths that the path of an option stands for, by its number below
/// [`PARTITIONS`]. A short one begins with a partition, wherever its disk is, or with a file, on
/// any file system.
fn expand(s: &mut State, path: &[u8], i: usize) -> Option<Copied> {
    let (first, rest) = split(path)?;
    let mut whole = Copied::new();
    match (first.kind, first.sub) {
        (4, 1) => {
            let known = s.volumes.parts.get(i)?.as_ref()?;
            if !known.is_named(first.data) {
                return None;
            }
            whole.add(path_of(s, known.handle)?)?;
            whole.add(rest)?;
        }
        (4, 4) => {
            let handle = s.volumes.systems.get(i)?.as_ref()?.handle;
            whole.add(path_of(s, handle)?)?;
            whole.add(path)?;
        }
        _ if i == 0 => whole.add(path)?,
        _ => return None,
    }
    Some(whole)
}

/// The path of the fallback program on a file system, if that is on the device that `on` names.
fn fallback_of(s: &mut State, system: usize, on: Option<&[u8]>) -> Option<Copied> {
    let handle = s.volumes.systems.get(system)?.as_ref()?.handle;
    let own = path_of(s, handle)?;
    if on.is_some_and(|on| !own.starts_with(open(on))) {
        return None;
    }
    let mut whole = Copied::new();
    whole.add(own)?;
    whole.add(&FALLBACK)?;
    whole.add(&END_WHOLE)?;
    Some(whole)
}

/// What a program is told.
struct What {
    /// The number of the option that names it.
    current: Option<u16>,
    /// The option's bytes for it.
    data: Block,
}

/// Loads the program that a path names, and starts it. One that cannot have the option's bytes is
/// not started, since it would do something else than the option says.
fn start(path: &Copied, what: &What) {
    let Some(at) = with(|s| path.publish(s)) else {
        return;
    };
    let firmware = with(|s| s.images.firmware());
    let mut handle: Handle = 0;
    let place = (&raw mut handle).expose_provenance() as Address;
    let loaded = images::load_image(1, firmware, at, 0, 0, place);
    free((at, 0));
    let handle = core::hint::black_box(handle);
    let _ = describe_all(path.get(), &mut Console);
    if loaded != Status::SUCCESS {
        let _ = match loaded {
            Status::NOT_FOUND => writeln!(Console, " is not there"),
            Status(number) => writeln!(Console, " cannot be loaded: {number:#x}"),
        };
        return;
    }
    let given = with(|s| give(s, handle, what.data));
    let Ok(data) = given.inspect_err(|Status(number)| {
        let _ = writeln!(Console, " cannot have its load options: {number:#x}");
    }) else {
        let _ = images::unload_image(handle);
        return;
    };
    let _ = writeln!(Console, " starts");
    with(|s| {
        let current = what.current.map(u16::to_le_bytes);
        let current = current.as_ref().map_or(&[][..], |bytes| bytes);
        let _ = runtime::write(s.own, variables::BOOT_CURRENT, current);
        time::set_watchdog(s, PATIENCE);
    });
    #[cfg(feature = "counted")]
    crate::processor::say_executed("the first program starts");
    let Status(number) = images::start_image(handle, 0, 0);
    let _ = writeln!(Console, "it came back with {number:#x}");
    let stays = with(|s| {
        time::set_watchdog(s, 0);
        let _ = runtime::write(s.own, variables::BOOT_CURRENT, &[]);
        s.handles.find(handle, protocol(LOADED_IMAGE)).is_ok()
    });
    // A driver that stays keeps what it was given.
    if !stays {
        free(data);
    }
}

/// Gives a program a copy of the option's bytes for it.
fn give(s: &mut State, handle: Handle, data: Block) -> Result<Block, Status> {
    if data.1 == 0 {
        return Ok((0, 0));
    }
    let found = s.handles.find(handle, protocol(LOADED_IMAGE));
    let own = found.map_err(|_| Status::NOT_FOUND)?;
    let options_size = u32::try_from(data.1).map_err(|_| Status::OUT_OF_RESOURCES)?;
    let image: LoadedImage = s.reach.load(own)?;
    let options = s.memory.allocate_pool(Kind::LOADER_DATA, data.1)?;
    let image = LoadedImage {
        options_size,
        options,
        ..image
    };
    let copied = s.reach.copy(data.0, options, data.1);
    let done = copied.and_then(|()| s.reach.store(own, image));
    if done.is_err() {
        let _ = s.memory.free_pool(options);
    }
    done.map(|()| (options, data.1))
}

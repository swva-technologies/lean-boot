// SPDX-License-Identifier: MIT
//! What this program does when it is started by itself.

use lean_boot_uefi::protocols::{LOADED_IMAGE, LoadedImage, Unload};
use lean_boot_uefi::{Address, EVENT_NOTIFY_SIGNAL, EVENT_TIMER, Event, Handle, Status, tpl};

use crate::guest::{ABORTED, at, call, handle, read, same, write};
use crate::handles::{A, install};
use crate::memory::pool;

/// Returns at once.
pub(crate) const RETURNS: u64 = 30;
/// Leaves by `Exit` with an error and some data.
pub(crate) const EXITS: u64 = 31;
/// Starts another one, and tries to make its parent leave.
pub(crate) const NESTS: u64 = 32;
/// Has a function that lets it be unloaded.
pub(crate) const UNLOADS: u64 = 33;

/// Gives its parent, and a handle that it makes, a protocol that a driver looks for.
pub(crate) const MAKES: u64 = 34;
/// The interface of that protocol.
pub(crate) const MADE: Address = 34;

/// Takes a partition out of a table, and does not say so.
pub(crate) const REWRITES: u64 = 35;

/// Says which load option has started it.
pub(crate) const SAYS: u64 = 36;
/// Does not end for a long time.
pub(crate) const WAITS: u64 = 37;

pub(crate) fn run(part: u64) -> Status {
    match part {
        RETURNS => Status::SUCCESS,
        EXITS => deep(20),
        NESTS => nest(),
        SAYS => crate::options::say(),
        WAITS => crate::options::wait(),
        REWRITES => crate::files::drop_fourth(),
        MAKES => {
            let parent = read::<LoadedImage>(own(handle())).parent;
            let (made, _) = install(0, &A, MADE);
            if made == Status::SUCCESS {
                install(parent, &A, MADE).0
            } else {
                made
            }
        }
        UNLOADS => {
            let own = own(handle());
            let unload = at(unload as Unload as *const ());
            write(
                own,
                LoadedImage {
                    unload,
                    ..read(own)
                },
            );
            Status::SUCCESS
        }
        _ => Status::UNSUPPORTED,
    }
}

pub(crate) fn own(image: Handle) -> Address {
    let mut own = 0;
    let _ = call!(handle_protocol(image, at(&LOADED_IMAGE), at(&raw mut own)));
    own
}

unsafe extern "efiapi" fn unload(image: Handle) -> Status {
    if image == handle() {
        Status::SUCCESS
    } else {
        ABORTED
    }
}

unsafe extern "efiapi" fn nothing(_: Event, _: Address) {}

/// Leaves from below some calls. The stack above is given up.
#[inline(never)]
fn deep(more: u64) -> Status {
    let some = core::hint::black_box([more; 16]);
    if more != 0 {
        let below = deep(more - 1);
        core::hint::black_box(some);
        return below;
    }
    let mut event = 0;
    let kind = EVENT_TIMER | EVENT_NOTIFY_SIGNAL;
    let function = at(nothing as unsafe extern "efiapi" fn(Event, Address) as *const ());
    let _ = call!(create_event(
        kind,
        tpl::CALLBACK,
        function,
        0,
        at(&raw mut event)
    ));
    let _ = call!(set_timer(event, 1, 10_000));
    let mut key = 0_u64;
    let watches = call!(register_protocol_notify(at(&A), event, at(&raw mut key)));
    if watches != Status::SUCCESS {
        return watches;
    }
    let (_, data) = pool(4, 10);
    let text: [u16; 5] = [b'b', b'y', b'e', b'!', 0].map(u16::from);
    call!(copy_mem(data, at(&text), 10));
    let _ = call!(raise_tpl(tpl::NOTIFY));
    call!(exit(handle(), ABORTED, 10, data))
}

fn nest() -> Status {
    let parent = read::<LoadedImage>(own(handle())).parent;
    // Only the program that runs can leave.
    same!(
        call!(exit(parent, Status::SUCCESS, 0, 0)),
        Status::INVALID_PARAMETER
    );
    let mine: LoadedImage = read(own(handle()));
    let mut options: crate::guest::Options = read(mine.options);
    let mut image = 0;
    let loaded = call!(load_image(
        0,
        handle(),
        0,
        options.file,
        options.length,
        at(&raw mut image)
    ));
    if loaded != Status::SUCCESS {
        return loaded;
    }
    options.part = EXITS;
    let theirs = own(image);
    write(
        theirs,
        LoadedImage {
            options_size: 32,
            options: at(&options),
            ..read(theirs)
        },
    );
    // Its data goes, because nobody asks for it.
    let ended = call!(start_image(image, 0, 0));
    if ended == ABORTED && crate::guest::conclude("inner program") == Status::SUCCESS {
        Status::SUCCESS
    } else {
        Status::DEVICE_ERROR
    }
}

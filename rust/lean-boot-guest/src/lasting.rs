// SPDX-License-Identifier: MIT
//! Variables on the disk that keeps them over a restart.

use lean_boot_uefi::devices::BLOCK_IO;
use lean_boot_uefi::protocols::DEVICE_PATH;
use lean_boot_uefi::{Address, Status, tpl};

use crate::devices::{handles, protocol};
use crate::events::clock;
use crate::guest::{ABORTED, Options, call, conclude, read, run, same};
use crate::leave::leave;
use crate::options::prepare_two;
use crate::secure::DATABASE;
use crate::variables::{BOOT, BOTH, GLOBAL, LASTS, OURS, get, set};

/// Where `scripts/test_firmware.py` puts the registers of that disk.
const DISK: Address = 0xa00_3e00;
const DONE: Status = Status::SUCCESS;

/// The state of the disk, by its register. No other device uses the firmware's queue there.
fn state() -> u32 {
    read(DISK + 0x70)
}

/// Turns the machine off.
fn off() -> Status {
    run!(reset_system(2, DONE, 0, 0));
    Status::DEVICE_ERROR
}

/// Makes load options that last, says which one is next, and ends boot services.
pub(crate) fn prepare(options: &Options) -> Status {
    // The disk itself is not to be seen.
    let (found, count) = handles(&BLOCK_IO);
    let mut paths = found.iter().take(count).map(|h| protocol(*h, &DEVICE_PATH));
    same!(paths.any(|path| read::<u64>(path + 20) == DISK), false);
    same!(state(), 15);
    prepare_two(options);
    // These do not last, and the first does not even change what is saved.
    same!(set("Volatile", &OURS, BOTH, b"x"), DONE);
    same!(set("Early", &OURS, BOOT | 1, b"x"), DONE);
    // From a function that nothing may interrupt it works as well.
    let level = call!(raise_tpl(tpl::NOTIFY));
    same!(set("BootNext", &GLOBAL, LASTS, &[2, 0]), DONE);
    call!(restore_tpl(level));
    same!(leave(), DONE);
    // It has let go of its memory, like the others.
    same!(state(), 0);
    let _ = conclude("lasting variables");
    off()
}

/// Sets lasting variables on a machine without a disk for them.
pub(crate) fn without(options: &Options) -> Status {
    prepare_two(options);
    let _ = conclude("without a disk");
    ABORTED
}

/// Goes through what the first start has left. `Boot####` and the rest are for the boot manager.
pub(crate) fn look() -> Status {
    same!(get::<1>("Volatile", &OURS).0, Status::NOT_FOUND);
    // Without Secure Boot, one lasts that only programs before the system can see.
    same!(get::<1>("Early", &OURS), (DONE, BOOT | 1, 1, *b"x"));
    same!(get::<2>("BootOrder", &GLOBAL), (DONE, LASTS, 2, [1, 0]));
    same!(get::<2>("BootNext", &GLOBAL).0, Status::NOT_FOUND);
    let _ = conclude("what is left");
    ABORTED
}

/// Saves on a disk that takes one write, and does not answer the next.
pub(crate) fn silent() -> Status {
    same!(set("First", &OURS, LASTS, b"abc"), DONE);
    let timed = |name, data| {
        let (before, frequency) = clock();
        let status = set(name, &OURS, LASTS, data);
        (status, (clock().0 - before) / (frequency / 10))
    };
    let (status, tenths) = timed("First", b"def");
    same!(status, Status::DEVICE_ERROR);
    same!((50..60).contains(&tenths), true);
    // Nobody waits for it again, and what could not be saved was not changed.
    same!(timed("Second", b"def"), (Status::DEVICE_ERROR, 0));
    same!(get::<3>("First", &OURS), (DONE, LASTS, 3, *b"abc"));
    same!(get::<3>("Second", &OURS).0, Status::NOT_FOUND);
    // What does not last needs no disk, and what changes nothing neither.
    same!(set("Volatile", &OURS, BOTH, b"x"), DONE);
    same!(set("First", &OURS, LASTS, b"abc"), DONE);
    let _ = conclude("a silent disk");
    ABORTED
}

/// Looks at variables that `scripts/test_firmware.py` has put on the disk.
pub(crate) fn foreign(secure: bool) -> Status {
    let missing = Status::NOT_FOUND;
    let own = |name| {
        let (status, attributes, size, data) = get::<1>(name, &GLOBAL);
        (status, (attributes, size, data))
    };
    if secure {
        // What the firmware says counts, and no setting comes back that the system could not see.
        same!(own("SecureBoot"), (DONE, (BOTH, 1, [1])));
        same!(own("SetupMode"), (DONE, (BOTH, 1, [0])));
        same!(get::<1>("db", &DATABASE).0, Status::BUFFER_TOO_SMALL);
        same!(get::<1>("Early", &OURS).0, missing);
    } else {
        same!(own("SecureBoot").0, missing);
        same!(own("SetupMode").0, missing);
        same!(get::<1>("db", &DATABASE).0, missing);
        same!(get::<1>("Early", &OURS), (DONE, BOOT | 1, 1, *b"x"));
    }
    same!(own("PK").0, missing);
    same!(get::<1>("dbx", &DATABASE).0, missing);
    let lasts = get::<16>("Lasts", &OURS);
    same!(lasts, (DONE, LASTS, 16, *b"one that is good"));
    let _ = conclude("variables of somebody else");
    ABORTED
}

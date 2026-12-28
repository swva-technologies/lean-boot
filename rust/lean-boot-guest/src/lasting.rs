// SPDX-License-Identifier: MIT
//! Variables on the disk that keeps them over a restart.

use core::arch::naked_asm;
use core::fmt::Write;

use lean_boot_uefi::devices::{BLOCK_IO, BlockIo, Media};
use lean_boot_uefi::protocols::{DEVICE_PATH, RUNTIME_PROPERTIES_TABLE};
use lean_boot_uefi::{Address, Status, tpl};

use crate::devices::{handles, protocol};
use crate::events::clock;
use crate::guest::{ABORTED, Console, Options, at, call, conclude, read, run, same, write};
use crate::leave::leave;
use crate::memory::map;
use crate::options::prepare_two;
use crate::secure::DATABASE;
use crate::tables::find;
use crate::variables::{BOOT, BOTH, GLOBAL, LASTS, OURS, get, set};

/// Where `scripts/test_firmware.py` puts the registers of that disk.
pub(crate) const DISK: Address = 0xa00_3e00;
const DONE: Status = Status::SUCCESS;
const FAILED: Status = Status::DEVICE_ERROR;
/// What cannot change once boot services have ended.
const REFUSED: Status = Status::WRITE_PROTECTED;

/// The state of the disk, by its register.
fn state() -> u32 {
    read(DISK + 0x70)
}

/// Turns the machine off.
fn off() -> Status {
    run!(reset_system(2, DONE, 0, 0));
    FAILED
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

/// Sets one that lasts, and gives how many tenths of a second that took too.
fn timed(name: &str, data: &[u8]) -> (Status, u64) {
    let (before, frequency) = clock();
    let status = set(name, &OURS, LASTS, data);
    (status, (clock().0 - before) / (frequency / 10))
}

/// Saves on a disk that takes one write, and does not answer the next.
pub(crate) fn silent() -> Status {
    same!(set("First", &OURS, LASTS, b"abc"), DONE);
    let (status, tenths) = timed("First", b"def");
    same!(status, FAILED);
    same!((50..60).contains(&tenths), true);
    // Nobody waits for it again, and what could not be saved was not changed.
    same!(timed("Second", b"def"), (FAILED, 0));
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

/// The bytes of stack that UEFI lets a runtime service count on.
const SMALL: usize = 8192;
/// What it holds before anybody uses it.
const PAINT: u64 = 0x5a5a_5a5a_5a5a_5a5a;

/// A stack.
#[repr(C, align(16))]
struct Stack([u64; SMALL / 8]);

/// Calls a function on another stack.
#[unsafe(naked)]
extern "C" fn on_stack(end: Address, work: extern "C" fn()) {
    naked_asm!(
        "stp x29, x30, [sp, #-32]!",
        "str x19, [sp, #16]",
        "mov x19, sp",
        "mov sp, x0",
        "blr x1",
        "mov sp, x19",
        "ldr x19, [sp, #16]",
        "ldp x29, x30, [sp], #32",
        "ret",
    )
}

/// Changes the order of the options, on a small stack.
extern "C" fn turn_round() {
    same!(set("BootOrder", &GLOBAL, LASTS, &[2, 0, 1, 0]), DONE);
}

/// Changes variables as an operating system does, at the old addresses.
pub(crate) fn later(options: &Options) -> Status {
    prepare_as_before(options);
    // The operating system is told that it can, and where the registers and the memory for that are.
    let properties = find(RUNTIME_PROPERTIES_TABLE).unwrap_or(0);
    same!(read::<u32>(properties + 4), 0x24f0);
    let stays = |kind, start| {
        map(|all| {
            all.iter()
                .any(|d| d[0] == kind && d[1] == start && d[4] >> 63 == 1)
        })
        .0
    };
    same!((stays(11, 0xa00_0000), stays(6, 0x5700_0000)), (true, true));
    same!(leave(), DONE);
    same!(state(), 0);
    let mut stack = Stack([PAINT; SMALL / 8]);
    let start = at(stack.0.as_mut_ptr());
    on_stack(start + SMALL as u64, turn_round);
    let words = (0..SMALL as u64).step_by(8);
    let free = words
        .take_while(|i| read::<u64>(start + i) == PAINT)
        .count();
    let used = SMALL - 8 * free;
    let _ = writeln!(Console, "a save takes {used} bytes of stack");
    same!(used < SMALL / 2, true);
    // The device is off again.
    same!(state(), 0);
    same!(
        get::<4>("BootOrder", &GLOBAL),
        (DONE, LASTS, 4, [2, 0, 1, 0])
    );
    same!(set("Later", &OURS, LASTS, b"the system's"), DONE);
    same!(set("Later", &OURS, LASTS | 0x40, b" own"), DONE);
    same!(set("First", &OURS, 0, b""), DONE);
    // Everything else stays as it is.
    same!(set("New", &OURS, BOTH, b"x"), REFUSED);
    same!(set("Volatile", &OURS, BOTH, b"y"), REFUSED);
    same!(set("Volatile", &OURS, 0, b""), REFUSED);
    same!(set("Early", &OURS, LASTS, b"y"), REFUSED);
    same!(set("Early", &OURS, 0, b""), REFUSED);
    same!(set("New", &OURS, BOOT | 1, b"x"), REFUSED);
    same!(set("BootCurrent", &GLOBAL, LASTS, b"x"), REFUSED);
    same!(set("Missing", &OURS, 0, b""), Status::NOT_FOUND);
    same!(get::<1>("Volatile", &OURS), (DONE, BOTH, 1, *b"x"));
    same!(get::<1>("Early", &OURS).0, Status::NOT_FOUND);
    let _ = conclude("saved by the system");
    off()
}

/// Two options, and variables of each kind.
fn prepare_as_before(options: &Options) {
    prepare_two(options);
    same!(set("First", &OURS, LASTS, b"abc"), DONE);
    same!(set("Volatile", &OURS, BOTH, b"x"), DONE);
    same!(set("Early", &OURS, BOOT | 1, b"x"), DONE);
}

/// Saves on a disk that takes one write, and does not answer the next, which comes after the end of boot
/// services.
pub(crate) fn later_silent() -> Status {
    same!(set("First", &OURS, LASTS, b"abc"), DONE);
    same!(leave(), DONE);
    let (status, tenths) = timed("First", b"def");
    same!(status, FAILED);
    same!((50..60).contains(&tenths), true);
    same!(timed("Second", b"def"), (FAILED, 0));
    same!(get::<3>("First", &OURS), (DONE, LASTS, 3, *b"abc"));
    same!(get::<3>("Second", &OURS).0, Status::NOT_FOUND);
    same!(state(), 0);
    let _ = conclude("silent for the system");
    off()
}

/// Somebody else saves on the disk, which is also the first one that programs see, before the system does.
pub(crate) fn overtaken() -> Status {
    same!(set("First", &OURS, LASTS, b"abc"), DONE);
    let (found, count) = handles(&BLOCK_IO);
    let mut disks = found.iter().take(count).map(|h| protocol(*h, &BLOCK_IO));
    let large = |io: &Address| read::<Media>(read::<BlockIo>(*io).media).last_block == 2047;
    let io = disks.find(large).unwrap_or(0);
    let calls: BlockIo = read(io);
    let media = read::<Media>(calls.media).id;
    let mut block = [0_u8; 512];
    let place = at(block.as_mut_ptr());
    // The number of the second copy goes up, as with one more save in between.
    // SAFETY: as UEFI has it.
    same!(unsafe { (calls.read)(io, media, 128, 512, place) }, DONE);
    write(place + 8, read::<u64>(place + 8) + 2);
    // SAFETY: as above.
    same!(unsafe { (calls.write)(io, media, 128, 512, place) }, DONE);
    same!(leave(), DONE);
    let (status, tenths) = timed("First", b"def");
    same!((status, tenths < 10), (FAILED, true));
    same!(timed("Second", b"def"), (FAILED, 0));
    same!(get::<3>("First", &OURS), (DONE, LASTS, 3, *b"abc"));
    let _ = conclude("overtaken");
    off()
}

/// Saves on a disk that may do anything. Each time it works or it does not, and after it once has not, it never does.
pub(crate) fn try_later() -> Status {
    let mut now = *b"0";
    let first = set("Tried", &OURS, LASTS, &now);
    let properties = find(RUNTIME_PROPERTIES_TABLE).unwrap_or(0);
    let used = read::<u32>(properties + 4) & 0x40 != 0;
    same!(leave(), DONE);
    let mut good = 0;
    if !used {
        same!(
            (first, set("Tried", &OURS, LASTS, b"1")),
            (DONE, Status::UNSUPPORTED)
        );
    } else if first == DONE {
        let mut last = DONE;
        for new in *b"12345678" {
            let status = set("Tried", &OURS, LASTS, &[new]);
            same!(status == last || status == FAILED, true);
            last = status;
            if status == DONE {
                now = [new];
                good += 1;
            }
            same!(get::<1>("Tried", &OURS), (DONE, LASTS, 1, now));
        }
    }
    let _ = writeln!(Console, "{good} saves at the end");
    let _ = conclude("tried");
    off()
}

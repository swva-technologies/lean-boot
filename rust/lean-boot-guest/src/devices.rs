// SPDX-License-Identifier: MIT
//! The disks, the console and the random numbers.

use lean_boot_uefi::devices::{
    BLOCK_IO, BlockIo, InputKey, KeyData, KeyNotify, Media, OutputMode, RANDOM, RANDOM_RAW, Random,
    TEXT_INPUT, TEXT_INPUT_EX, TEXT_OUTPUT, TextInput, TextInputEx, TextOutput,
};
use lean_boot_uefi::protocols::DEVICE_PATH;
use lean_boot_uefi::{Address, Guid, Handle, Status};

use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

use crate::guest::{ABORTED, NOWHERE, at, call, conclude, read, same, system, write};
use crate::memory::pool;

const DONE: Status = Status::SUCCESS;
const BAD: Status = Status::INVALID_PARAMETER;

/// Calls a function of a protocol.
macro_rules! ask {
    ($protocol:expr, $name:ident($($argument:expr),* $(,)?)) => {{
        let function = $protocol.$name;
        // SAFETY: a good call is as UEFI has it, and a bad one is what the test is about.
        unsafe { function($($argument),*) }
    }};
}
pub(crate) use ask;

/// The address of a protocol on a handle, or 0.
pub(crate) fn protocol(handle: Handle, guid: &Guid) -> Address {
    let mut place = 0;
    let _ = call!(handle_protocol(handle, at(guid), at(&raw mut place)));
    place
}

/// The handles with a protocol, up to eight, and how many there are.
pub(crate) fn handles(guid: &Guid) -> ([Handle; 8], usize) {
    let (mut found, mut size) = ([0; 8], 64_u64);
    let place = at(found.as_mut_ptr());
    let status = call!(locate_handle(2, at(guid), 0, at(&raw mut size), place));
    let count = if status == DONE { size as usize / 8 } else { 0 };
    (found, count)
}

/// The word that the tests put at each place of a disk.
fn word(i: u64) -> u64 {
    i.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ i
}

/// Whether bytes at an address are those of the disk from a word on, or their opposite.
fn holds(data: Address, first: u64, words: u64, opposite: bool) -> bool {
    (0..words).all(|i| {
        let wanted = word(first + i) ^ if opposite { u64::MAX } else { 0 };
        read::<[u8; 8]>(data + 8 * i) == wanted.to_le_bytes()
    })
}

pub(crate) fn disks() -> Status {
    let (found, count) = handles(&BLOCK_IO);
    same!(count, 3);
    for &handle in &found[..count] {
        let this = protocol(handle, &BLOCK_IO);
        let io = read::<BlockIo>(this);
        let media = read::<Media>(io.media);
        same!(io.revision, 0x2001f);
        same!((media.removable, media.present, media.partition), (0, 1, 0));
        let size = u64::from(media.block_size);
        // The writable disk with small blocks is larger than the others.
        let (fixed, small) = (media.read_only == 1, size == 512);
        let blocks = if small && !fixed {
            6144
        } else {
            (1 << 20) / size
        };
        same!(
            (media.last_block, size == 512 || size == 4096),
            (blocks - 1, true)
        );
        same!(protocol(handle, &DEVICE_PATH) != 0, true);
        reads(this, &io, blocks, size);
        refusals(this, &io, blocks, size);
        if fixed {
            same!(
                ask!(io, write(this, 0, 0, size, NOWHERE)),
                Status::WRITE_PROTECTED
            );
        } else {
            writes(this, &io, blocks, size);
        }
        same!(ask!(io, reset(this, 0)), DONE);
        reads(this, &io, blocks, size);
    }
    conclude("disks")
}

/// Reads of several lengths and places, some to an address that is odd.
fn reads(this: Address, io: &BlockIo, blocks: u64, size: u64) {
    let (_, data) = pool(2, blocks * size + 9);
    for (first, count) in [
        (0, 1),
        (blocks - 1, 1),
        (3, 5),
        (1, blocks / 4),
        (0, blocks),
    ] {
        for odd in [0, 1, 8] {
            let (to, length) = (data + odd, count * size);
            write(to + length, 0x5a_u8);
            same!(ask!(io, read(this, 0, first, length, to)), DONE);
            // The part of the writable disks that the test changes is left out.
            let words = if count == blocks { 300 } else { length / 8 };
            same!(holds(to, first * size / 8, words, false), true);
            same!(read::<u8>(to + length), 0x5a);
        }
    }
    same!(call!(free_pool(data)), DONE);
}

/// Calls that are wrong, or do nothing.
fn refusals(this: Address, io: &BlockIo, blocks: u64, size: u64) {
    let (_, data) = pool(2, size);
    for function in [io.read, io.write] {
        let refused = |this, media, first, size, data| {
            // SAFETY: as in `ask!`.
            unsafe { function(this, media, first, size, data) }
        };
        for other in [0, this + 8, NOWHERE] {
            same!(refused(other, 0, 0, size, data), BAD);
        }
        same!(refused(this, 1, u64::MAX, 0, 0), DONE);
        same!(refused(this, 1, 0, size, data), Status::MEDIA_CHANGED);
        if function as usize == io.write as usize && read::<Media>(io.media).read_only == 1 {
            continue;
        }
        for length in [1, size - 1, size + 1] {
            same!(refused(this, 0, 0, length, data), Status::BAD_BUFFER_SIZE);
        }
        for first in [blocks, blocks + 1, u64::MAX, u64::MAX / size + 1] {
            same!(refused(this, 0, first, size, data), BAD);
        }
        same!(refused(this, 0, 1, blocks * size, data), BAD);
        for place in [0, NOWHERE, u64::MAX] {
            same!(refused(this, 0, 0, size, place), BAD);
        }
    }
    same!(ask!(io, flush(0)), BAD);
    same!(ask!(io, reset(0, 0)), BAD);
    same!(ask!(io, flush(this)), DONE);
    same!(call!(free_pool(data)), DONE);
}

/// Writes the opposite of what a part of the disk holds. The host looks at it again.
fn writes(this: Address, io: &BlockIo, blocks: u64, size: u64) {
    let (first, count) = (blocks / 2, blocks / 4);
    let (_, data) = pool(2, blocks * size);
    let word_of = |block| block * size / 8;
    for i in 0..word_of(count) {
        write(data + 1 + 8 * i, !word(word_of(first) + i));
    }
    same!(
        ask!(io, write(this, 0, first, count * size, data + 1)),
        DONE
    );
    same!(ask!(io, flush(this)), DONE);
    same!(ask!(io, read(this, 0, 0, blocks * size, data)), DONE);
    for (start, end, opposite) in [
        (0, first, false),
        (first, first + count, true),
        (first + count, blocks, false),
    ] {
        let words = word_of(end - start);
        same!(
            holds(data + start * size, word_of(start), words, opposite),
            true
        );
    }
    same!(call!(free_pool(data)), DONE);
}

/// A string as programs pass it.
pub(crate) fn text<const N: usize>(text: &str) -> [u16; N] {
    let mut units = [0; N];
    units
        .iter_mut()
        .zip(text.encode_utf16())
        .for_each(|(to, unit)| *to = unit);
    units
}

pub(crate) fn console() -> Status {
    let table = system();
    let (handle, this) = (table.console_out_handle, table.console_out);
    same!(
        (table.console_in_handle, table.standard_error_handle),
        (handle, handle)
    );
    same!(
        (protocol(handle, &TEXT_OUTPUT), table.standard_error),
        (this, this)
    );
    same!(protocol(handle, &TEXT_INPUT), table.console_in);
    same!(protocol(handle, &DEVICE_PATH) != 0, true);
    output(this);
    input(table.console_in, protocol(handle, &TEXT_INPUT_EX));
    random();
    crate::paths::test();
    conclude("console, entropy and paths")
}

fn output(this: Address) {
    let out = read::<TextOutput>(this);
    let mode = || read::<OutputMode>(out.mode);
    let cursor = || (mode().column, mode().row, mode().attribute, mode().cursor);
    same!((mode().most, mode().mode), (1, 0));
    same!(ask!(out, reset(this, 0)), DONE);
    same!(cursor(), (0, 0, 7, 1));
    let hello = text::<20>("Héllo, wörld — ✓\r\n");
    same!(ask!(out, output(this, at(&hello))), DONE);
    same!(cursor(), (0, 1, 7, 1));
    same!(ask!(out, test(this, at(&hello))), DONE);
    // One that no terminal shows is printed as a question mark.
    let odd = [65_u16, 0x1b, 0xd800, 66, 0];
    same!(ask!(out, test(this, at(&odd))), Status::UNSUPPORTED);
    same!(
        ask!(out, output(this, at(&odd))),
        Status::WARN_UNKNOWN_GLYPH
    );
    same!(cursor(), (4, 1, 7, 1));
    // More than a page, from an odd address.
    let (_, long) = pool(2, 20_003);
    for i in 0..10_000 {
        write(long + 1 + 2 * i, b'a' as u16 + (i % 26) as u16);
    }
    write(long + 20_001, 0_u16);
    same!(ask!(out, output(this, long + 1)), DONE);
    same!(cursor(), (4, 24, 7, 1));
    same!(call!(free_pool(long)), DONE);

    let (mut columns, mut rows) = (1_u64, 1_u64);
    let (c, r) = (at(&raw mut columns), at(&raw mut rows));
    same!(ask!(out, query_mode(this, 0, c, r)), DONE);
    same!((read::<u64>(c), read::<u64>(r)), (80, 25));
    same!(ask!(out, query_mode(this, 1, c, r)), Status::UNSUPPORTED);
    same!(ask!(out, query_mode(this, 0, 0, r)), BAD);
    same!(ask!(out, set_attribute(this, 0x1e)), DONE);
    same!(ask!(out, set_attribute(this, 0x80)), Status::UNSUPPORTED);
    same!(ask!(out, set_cursor(this, 3, 4)), DONE);
    for (column, row) in [(80, 0), (0, 25), (u64::MAX, 0)] {
        same!(
            ask!(out, set_cursor(this, column, row)),
            Status::UNSUPPORTED
        );
    }
    same!(ask!(out, show_cursor(this, 0)), DONE);
    same!(cursor(), (3, 4, 0x1e, 0));
    same!(ask!(out, set_mode(this, 1)), Status::UNSUPPORTED);
    same!(ask!(out, set_mode(this, 0)), DONE);
    same!(ask!(out, clear(this)), DONE);
    same!(cursor(), (0, 0, 0x1e, 0));
    for bad in [0, NOWHERE] {
        same!(ask!(out, output(this, bad)), BAD);
        same!(ask!(out, test(this, bad)), BAD);
        same!(ask!(out, output(bad, at(&hello))), BAD);
        same!(ask!(out, reset(bad, 0)), BAD);
    }
}

fn input(this: Address, this_ex: Address) {
    let (input, ex) = (read::<TextInput>(this), read::<TextInputEx>(this_ex));
    let mut data = KeyData {
        key: InputKey { scan: 5, char: 5 },
        shift: 5,
        toggle: 5,
        padding: [5; 3],
    };
    let place = at(&raw mut data);
    let none = Status::NOT_READY;
    same!(ask!(input, reset(this, 0)), DONE);
    same!(ask!(ex, reset(this_ex, 0)), DONE);
    same!(ask!(input, read_key(this, place)), none);
    same!(ask!(ex, read_key(this_ex, place)), none);
    let key = read::<KeyData>(place);
    same!(
        (key.key.scan, key.key.char, key.shift, key.toggle),
        (0, 0, 0, 0)
    );
    for event in [input.wait_for_key, ex.wait_for_key] {
        same!(call!(check_event(event)), none);
    }
    for (state, said) in [(0_u8, Status::UNSUPPORTED), (0x80, DONE)] {
        same!(ask!(ex, set_state(this_ex, at(&state))), said);
    }
    same!(ask!(ex, set_state(this_ex, 0)), BAD);
    same!(ask!(input, read_key(this, 0)), BAD);
    same!(ask!(ex, read_key(0, place)), BAD);

    let function = at(pressed as KeyNotify as *const ());
    let mut number = 0_u64;
    let number = at(&raw mut number);
    let mut register = |char, place| {
        write(at(&raw mut data), alone(char));
        ask!(
            ex,
            register_key_notify(this_ex, at(&raw const data), function, place)
        )
    };
    let mut known = [0; 8];
    for (i, known) in (0..).zip(&mut known) {
        same!(register(100 + i, number), DONE);
        *known = read::<u64>(number);
    }
    same!(register(100, number), DONE);
    same!(read::<u64>(number), known[0]);
    same!(register(108, number), Status::OUT_OF_RESOURCES);
    same!(register(100, 0), BAD);
    for number in known {
        same!(ask!(ex, unregister_key_notify(this_ex, number)), DONE);
        same!(ask!(ex, unregister_key_notify(this_ex, number)), BAD);
    }
    for bad in [0, NOWHERE, at(&raw const known)] {
        same!(
            ask!(ex, register_key_notify(this_ex, place, bad, number)),
            BAD
        );
    }
    same!(
        ask!(ex, register_key_notify(this_ex, 0, function, number)),
        BAD
    );
}

fn random() {
    let (found, count) = handles(&RANDOM);
    same!(count, 1);
    let this = protocol(found[0], &RANDOM);
    let random = read::<Random>(this);
    let mut size = 3_u64;
    let size = at(&raw mut size);
    let mut list = [Guid([0; 16]); 2];
    let list = at(list.as_mut_ptr());
    same!(
        ask!(random, get_info(this, size, 0)),
        Status::BUFFER_TOO_SMALL
    );
    same!(read::<u64>(size), 16);
    same!(ask!(random, get_info(this, size, 0)), BAD);
    same!(ask!(random, get_info(this, 0, list)), BAD);
    write(size, 32_u64);
    same!(ask!(random, get_info(this, size, list)), DONE);
    same!((read::<u64>(size), read::<Guid>(list)), (16, RANDOM_RAW));

    let (_, bytes) = pool(2, 5001);
    for (algorithm, length) in [(0, 1), (at(&RANDOM_RAW), 5000), (0, 1024), (0, 16)] {
        write(bytes + length, 0x5a_u8);
        same!(
            ask!(random, get_bytes(this, algorithm, length, bytes)),
            DONE
        );
        same!(read::<u8>(bytes + length), 0x5a);
        if length >= 1024 {
            // Every value comes up less than 60 times, all but certainly, and most come up.
            let mut times = [0_u32; 256];
            (0..length).for_each(|i| times[usize::from(read::<u8>(bytes + i))] += 1);
            same!(times.iter().all(|&n| n < 60), true);
            same!(times.iter().filter(|&&n| n > 0).count() > 200, true);
        }
    }
    let raw = at(&RANDOM_RAW);
    same!(
        ask!(random, get_bytes(this, at(&BLOCK_IO), 1, bytes)),
        Status::UNSUPPORTED
    );
    same!(ask!(random, get_bytes(this, raw, 0, bytes)), BAD);
    same!(ask!(random, get_bytes(this, NOWHERE, 1, bytes)), BAD);
    same!(ask!(random, get_bytes(0, raw, 1, bytes)), BAD);
    for bad in [0, NOWHERE] {
        same!(ask!(random, get_bytes(this, raw, 1, bad)), BAD);
    }
}

/// How many keys the function below was told of.
static PRESSED: AtomicU64 = AtomicU64::new(0);

/// A key with nothing held down.
fn alone(char: u16) -> KeyData {
    KeyData {
        key: InputKey { scan: 0, char },
        shift: 0,
        toggle: 0,
        padding: [0; 3],
    }
}

/// Counts, if it is told of the right key.
unsafe extern "efiapi" fn pressed(data: Address) -> Status {
    let data = read::<KeyData>(data);
    if (data.key.scan, data.key.char) == (0, u16::from(b'!')) {
        PRESSED.fetch_add(1, Relaxed);
    }
    DONE
}

/// Prints each key that comes, until it is a `q`. The host types and reads along.
pub(crate) fn session() -> Status {
    let table = system();
    let (this, out) = (table.console_in, read::<TextOutput>(table.console_out));
    let (input, ex) = (
        read::<TextInput>(this),
        protocol(table.console_in_handle, &TEXT_INPUT_EX),
    );
    let mut number = 0_u64;
    let registered = ask!(
        read::<TextInputEx>(ex),
        register_key_notify(
            ex,
            at(&alone(u16::from(b'!'))),
            at(pressed as KeyNotify as *const ()),
            at(&raw mut number)
        )
    );
    same!(registered, DONE);
    let say = |units: &[u16]| {
        same!(
            ask!(out, output(table.console_out, at(units.as_ptr()))),
            DONE
        );
    };
    say(&text::<9>("keys:\r\n"));
    let (events, mut index) = ([input.wait_for_key], 7_u64);
    loop {
        same!(
            call!(wait_for_event(1, at(&events), at(&raw mut index))),
            DONE
        );
        let mut key = InputKey { scan: 0, char: 0 };
        while ask!(input, read_key(this, at(&raw mut key))) == DONE {
            let key = read::<InputKey>(at(&raw const key));
            let digit = |value: u16, shift: u16| {
                let digit = value >> shift & 0xf;
                digit + if digit < 10 { 48 } else { 87 }
            };
            let part = |value| [12, 8, 4, 0].map(|shift| digit(value, shift));
            let ([a, b, c, d], [e, f, g, h]) = (part(key.scan), part(key.char));
            // Each character by itself, as many programs do.
            for unit in [a, b, c, d, u16::from(b':'), e, f, g, h, 13, 10] {
                say(&[unit, 0]);
            }
            if key.char == u16::from(b'q') {
                same!(PRESSED.load(Relaxed), 2);
                same!(
                    ask!(input, read_key(this, at(&raw const key))),
                    Status::NOT_READY
                );
                let _ = conclude("the session");
                // No other part is to follow.
                return ABORTED;
            }
        }
    }
}

/// Reads from a disk that takes longer than the firmware waits, and starts it again.
pub(crate) fn slow() -> Status {
    let (found, count) = handles(&BLOCK_IO);
    same!(count, 1);
    let this = protocol(found[0], &BLOCK_IO);
    let io = read::<BlockIo>(this);
    let (_, data) = pool(2, 512);
    same!(ask!(io, read(this, 0, 0, 512, data)), Status::DEVICE_ERROR);
    same!(ask!(io, read(this, 0, 0, 512, data)), Status::DEVICE_ERROR);
    same!(ask!(io, reset(this, 0)), DONE);
    same!(ask!(io, reset(0, 0)), BAD);
    let _ = conclude("a slow disk");
    ABORTED
}

/// Prints on a machine without a virtio console, where the text goes to the debug console.
pub(crate) fn plain() -> Status {
    let table = system();
    let out = read::<TextOutput>(table.console_out);
    let input = read::<TextInput>(table.console_in);
    let mut key = 0_u32;
    let place = at(&raw mut key);
    same!(protocol(table.console_out_handle, &DEVICE_PATH), 0);
    let line = text::<30>("text for ✓ anybody\r\n");
    same!(ask!(out, output(table.console_out, at(&line))), DONE);
    same!(
        ask!(input, read_key(table.console_in, place)),
        Status::NOT_READY
    );
    let _ = conclude("a plain console");
    ABORTED
}

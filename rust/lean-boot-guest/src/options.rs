// SPDX-License-Identifier: MIT
//! The boot manager. One part makes load options, and the boot manager then starts this program
//! again by some of them, from the disks that `scripts/test_firmware.py` makes.

use core::arch::asm;
use core::fmt::Write;

use lean_boot_uefi::devices::BLOCK_IO;
use lean_boot_uefi::files::FILE_SYSTEM;
use lean_boot_uefi::protocols::{DEVICE_PATH, LOADED_IMAGE, LoadedImage};
use lean_boot_uefi::{Address, Handle, Status};

use crate::child::{SAYS, WAITS};
use crate::devices::{handles, protocol};
use crate::guest::{ABORTED, Console, Options, conclude, handle, options, read, same};
use crate::variables::{BOTH, GLOBAL, LASTS, OURS, get, set};

const END: [u8; 4] = [0x7f, 0xff, 4, 0];

/// Bytes that are put after one another.
struct Bytes {
    data: [u8; 9600],
    length: usize,
}

impl Bytes {
    const fn new() -> Self {
        Self {
            data: [0; 9600],
            length: 0,
        }
    }

    fn add(&mut self, more: impl IntoIterator<Item = u8>) -> &mut Self {
        for byte in more {
            self.data[self.length] = byte;
            self.length += 1;
        }
        self
    }

    /// Adds a text in UCS-2, with its 0.
    fn text(&mut self, text: &str) -> &mut Self {
        self.add(text.encode_utf16().chain([0]).flat_map(u16::to_le_bytes))
    }

    /// Adds the node of a file.
    fn file(&mut self, name: &str) -> &mut Self {
        let size = 4 + 2 * (name.encode_utf16().count() as u16 + 1);
        self.add([4, 4]).add(size.to_le_bytes()).text(name)
    }

    /// Adds the nodes of a device path, without its end.
    fn nodes(&mut self, path: Address) -> &mut Self {
        let mut place = path;
        while read::<u8>(place) != 0x7f {
            let size = read::<u16>(place + 2);
            self.add((0..size.into()).map(|i| read::<u8>(place + i)));
            place += u64::from(size);
        }
        self
    }

    fn get(&self) -> &[u8] {
        &self.data[..self.length]
    }
}

/// Makes the variable `Boot####` of an option with these attributes, a path that `path` writes,
/// and bytes for the program.
fn make(number: u16, attributes: u32, data: &[u8], path: impl FnOnce(&mut Bytes)) {
    let mut whole = Bytes::new();
    path(&mut whole);
    whole.add(END);
    let mut option = Bytes::new();
    option
        .add(attributes.to_le_bytes())
        .add((whole.length as u16).to_le_bytes());
    option
        .text("An option")
        .add(whole.get().iter().copied())
        .add(data.iter().copied());
    same!(put(number, option.get()), Status::SUCCESS);
}

/// Sets the variable of an option.
fn put(number: u16, data: &[u8]) -> Status {
    let mut name = Name::default();
    let _ = write!(name, "Boot{number:04X}");
    set(
        core::str::from_utf8(&name.0).unwrap_or_default(),
        &GLOBAL,
        LASTS,
        data,
    )
}

/// The eight letters of an option's name.
#[derive(Default)]
struct Name([u8; 8], usize);

impl Write for Name {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        for byte in text.bytes() {
            self.0[self.1] = byte;
            self.1 += 1;
        }
        Ok(())
    }
}

fn order(numbers: &[u16]) {
    let mut bytes = Bytes::new();
    bytes.add(numbers.iter().flat_map(|number| number.to_le_bytes()));
    same!(
        set("BootOrder", &GLOBAL, LASTS, bytes.get()),
        Status::SUCCESS
    );
}

/// The bytes that tell this program what to do when an option starts it, and which one it is.
fn told(options: &Options, part: u64, number: u16) -> [u8; 32] {
    let words = [options.console, part, 0, number.into()];
    let mut bytes = [0; 32];
    for (to, word) in bytes.chunks_exact_mut(8).zip(words) {
        to.copy_from_slice(&word.to_le_bytes());
    }
    bytes
}

/// The paths of the volumes. Their nodes for a partition begin after 28 bytes.
fn volume(i: usize) -> Address {
    protocol(handles(&FILE_SYSTEM).0[i], &DEVICE_PATH)
}

/// Makes an option for each way to name a program, and for each way in which that can be wrong.
pub(crate) fn prepare(options: &Options) -> Status {
    let said = |number| told(options, SAYS, number);
    // The host attaches the disk with an MBR last, and it is found first.
    let (first, second) = (volume(1), volume(0));
    same!(put(2, b"abc"), Status::SUCCESS);
    make(3, 0, &said(3), |path| {
        path.nodes(first).file("\\first.efi");
    });
    make(4, 1, &said(4), |path| {
        path.nodes(first + 28).file("\\first.efi");
    });
    make(5, 1, &said(5), |path| {
        path.file("\\second.efi");
    });
    // A disk stands for the program that every disk can have.
    make(6, 1, &said(6), |path| {
        let (found, count) = handles(&BLOCK_IO);
        let whole = |handle: &Handle| {
            let path = protocol(*handle, &DEVICE_PATH);
            read::<u8>(path + 28) == 0x7f && read::<u64>(path + 20) == read::<u64>(first + 20)
        };
        let disk = found.into_iter().take(count).find(whole).unwrap_or(0);
        path.nodes(protocol(disk, &DEVICE_PATH));
    });
    make(7, 1, &said(7), |path| {
        path.nodes(second + 28).file("\\text.txt");
    });
    make(8, 1, &said(8), |path| {
        path.nodes(first + 28);
        // The signature of a partition that no disk has.
        path.data[path.length - 10] ^= 1;
        path.file("\\first.efi");
    });
    make(9, 1, &said(9), |path| {
        for _ in 0..9 {
            path.add([4, 4, 0, 4]).add([b'a'; 1020]);
        }
    });
    make(0xab, 1, &said(0xab), |path| {
        path.nodes(first).file("\\first.efi");
    });
    // One without a program of its own, and with a kind that is not to be started.
    make(0xc, 0x101, &said(0xc), |path| {
        path.file("\\first.efi");
    });
    order(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 0xc]);
    let next = set("BootNext", &GLOBAL, LASTS, &0xab_u16.to_le_bytes());
    same!(next, Status::SUCCESS);
    if conclude("options") == Status::SUCCESS {
        ABORTED
    } else {
        Status::DEVICE_ERROR
    }
}

/// Makes two options, of which the first is in the order.
pub(crate) fn prepare_two(options: &Options) {
    make(1, 1, &told(options, SAYS, 1), |path| {
        path.file("\\first.efi");
    });
    make(2, 1, &told(options, SAYS, 2), |path| {
        path.file("\\second.efi");
    });
    order(&[1]);
}

/// Makes an option whose program does not end.
pub(crate) fn prepare_long(options: &Options) -> Status {
    make(1, 1, &told(options, WAITS, 1), |path| {
        path.file("\\first.efi");
    });
    order(&[1]);
    ABORTED
}

/// Makes an option whose program takes all memory, one with more bytes for its program than are
/// left then, and one without any.
pub(crate) fn prepare_greedy() -> Status {
    make(1, 1, &[], |path| {
        path.file("\\greedy.efi");
    });
    make(2, 1, &[7; 9_000], |path| {
        path.file("\\small.efi");
    });
    make(3, 1, &[], |path| {
        path.file("\\small.efi");
    });
    order(&[1, 2, 3]);
    ABORTED
}

/// Makes an option that starts Linux.
pub(crate) fn prepare_linux() -> Status {
    let mut line = Bytes::new();
    line.text("console=ttyAMA0 initrd=\\init.cpio");
    make(1, 1, line.get(), |path| {
        path.file("\\linux.efi");
    });
    order(&[1]);
    same!(
        set("LeanBootTest", &OURS, BOTH, b"a variable of the test"),
        Status::SUCCESS
    );
    ABORTED
}

/// What this program does when an option has started it.
pub(crate) fn say() -> Status {
    let Some(options) = options() else {
        return Status::NOT_FOUND;
    };
    let number = (options.length as u16).to_le_bytes();
    same!(
        get::<2>("BootCurrent", &GLOBAL),
        (Status::SUCCESS, BOTH, 2, number)
    );
    // The next one is told once. It is still there only if it could not be taken away and was not started.
    same!(get::<2>("BootNext", &GLOBAL).3 == number, false);
    let own = read::<LoadedImage>(protocol(handle(), &LOADED_IMAGE));
    same!(own.device != 0, true);
    let _ = conclude("a started option");
    let _ = writeln!(Console, "option {:04X} started this", options.length);
    Status::SUCCESS
}

/// Waits for longer than the boot manager lets it.
pub(crate) fn wait() -> Status {
    // It spins, since the test has a clock that goes by the instructions.
    let mut now = 0_u64;
    for hundred in 1..5_u32 {
        let until = now + 100;
        while now < until {
            now = since_start();
        }
        let _ = writeln!(Console, "{hundred}00 seconds");
    }
    ABORTED
}

/// The seconds since the machine was started.
fn since_start() -> u64 {
    let (count, rate): (u64, u64);
    // SAFETY: only reads the clock.
    unsafe { asm!("mrs {}, cntvct_el0", "mrs {}, cntfrq_el0", out(reg) count, out(reg) rate) };
    count / rate
}

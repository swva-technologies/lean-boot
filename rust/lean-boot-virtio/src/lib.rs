// SPDX-License-Identifier: MIT
//! Virtio 1.2 devices behind MMIO registers (section 4.2).
//!
//! Whoever is behind a device can change its registers and the memory it shares at any time. So
//! the drivers reach both only through [`Bus`], read each number once into the firmware's own
//! memory, and give it to a proved core: `lean-boot-queue` for what is in a queue, and
//! `lean-boot-device` for the rest. Each device has an area of whole pages for its queues and
//! buffers, and is never told of any other address.

#![no_std]
#![forbid(unsafe_code)]

pub mod console;
pub mod disk;
pub mod entropy;
#[cfg(test)]
#[allow(clippy::pedantic, clippy::restriction)]
mod simulated;
#[cfg(test)]
#[allow(clippy::pedantic, clippy::restriction)]
mod tests;

#[cfg(test)]
extern crate std;

use core::fmt;

use lean_boot_device::{Features, Kind};
use lean_boot_queue::{Buffer, Made, Queue, REQUESTS, Received, Refusal, words};

/// `MagicValue`.
const MAGIC: u32 = 0;
/// `Version`.
const VERSION: u32 = 4;
/// `DeviceID`.
const DEVICE: u32 = 8;
/// `DeviceFeatures`, of which `DeviceFeaturesSel` picks a half.
const OFFERED: u32 = 0x10;
const OFFERED_HALF: u32 = 0x14;
/// `DriverFeatures` and `DriverFeaturesSel`.
const TAKEN: u32 = 0x20;
const TAKEN_HALF: u32 = 0x24;
/// `QueueSel`: the queue that the next registers are about.
const QUEUE: u32 = 0x30;
/// `QueueNumMax`: the most descriptors.
const QUEUE_MOST: u32 = 0x34;
/// `QueueNum`: how many are used.
const QUEUE_SIZE: u32 = 0x38;
/// `QueueReady`.
const QUEUE_READY: u32 = 0x44;
/// `QueueNotify`.
const NOTIFY: u32 = 0x50;
/// `InterruptACK`.
const ACKNOWLEDGE: u32 = 0x64;
/// `Status`.
const STATUS: u32 = 0x70;
/// The addresses of a queue's descriptors, its available ring and its used ring, each in two
/// halves.
const QUEUE_PARTS: [u32; 3] = [0x80, 0x90, 0xa0];
/// `ConfigGeneration`.
const GENERATION: u32 = 0xfc;
/// The configuration.
const CONFIGURATION: u32 = 0x100;
/// The bytes of registers that a device must have: up to the last field of a disk's
/// configuration that is read, its block size.
pub const EXTENT: u64 = CONFIGURATION as u64 + 24;

/// The bits of `Status`: the driver has seen the device, has a driver for it, has agreed on
/// features, and is ready.
const SEEN: u32 = 1;
const DRIVER: u32 = 2;
const READY: u32 = 4;
const FEATURES: u32 = 8;

/// The bytes of a page, on whose edges areas and queues begin.
pub const PAGE: u32 = 4096;
/// Where the available ring and the used ring are in the page of a queue. The descriptors are
/// at its start.
const AVAILABLE: u32 = 1024;
const USED: u32 = 2048;
/// Where that page has room for small buffers.
const SPARE: u32 = 3072;

/// A device as its driver reaches it: its registers, and the area of memory it shares.
///
/// Offsets are in bytes and are aligned to the size of the value. Outside the area a load gives 0 and a store
/// does nothing.
pub trait Bus {
    /// Loads a register.
    fn read(&mut self, register: u32) -> u32;
    /// Stores to one.
    fn write(&mut self, register: u32, value: u32);
    /// The address of the area, as the device knows it.
    fn base(&self) -> u64;
    /// How many bytes it has.
    fn size(&self) -> u32;
    /// Loads 8 bits of the area, once.
    fn load8(&mut self, at: u32) -> u8;
    /// Loads 16 bits, once.
    fn load16(&mut self, at: u32) -> u16;
    /// Loads 32 bits, once.
    fn load32(&mut self, at: u32) -> u32;
    /// Loads 64 bits, once.
    fn load64(&mut self, at: u32) -> u64;
    /// Stores 8 bits.
    fn store8(&mut self, at: u32, value: u8);
    /// Stores 16 bits.
    fn store16(&mut self, at: u32, value: u16);
    /// Stores 64 bits.
    fn store64(&mut self, at: u32, value: u64);

    /// Copies bytes out of the area, each loaded once. The offset need not be aligned.
    fn get(&mut self, mut at: u32, to: &mut [u8]) {
        // Words where both sides allow it, and single bytes elsewhere.
        let (words, rest) = if at.is_multiple_of(8) {
            to.as_chunks_mut::<8>()
        } else {
            (&mut [][..], to)
        };
        for word in words {
            *word = self.load64(at).to_ne_bytes();
            at = at.saturating_add(8);
        }
        for byte in rest {
            *byte = self.load8(at);
            at = at.saturating_add(1);
        }
    }

    /// Copies bytes into the area. The offset need not be aligned.
    fn put(&mut self, mut at: u32, from: &[u8]) {
        let (words, rest) = if at.is_multiple_of(8) {
            from.as_chunks::<8>()
        } else {
            (&[][..], from)
        };
        for word in words {
            self.store64(at, u64::from_ne_bytes(*word));
            at = at.saturating_add(8);
        }
        for byte in rest {
            self.store8(at, *byte);
            at = at.saturating_add(1);
        }
    }

    /// Sets bytes to zero, in whole words.
    fn clear(&mut self, at: u32, length: u32) {
        for word in 0..length >> 3 {
            self.store64(at.saturating_add(word << 3), 0);
        }
    }

    /// Lets no load or store pass that comes before or after.
    fn barrier(&mut self);
    /// Waits a moment, for a device that is not done with its reset. `round` says how many
    /// times this was called before. `false` if that was long enough.
    fn pause(&mut self, round: u32) -> bool;
}

/// Why a device cannot be used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Problem {
    /// It does not finish its reset.
    Stuck,
    /// It does not follow Virtio 1, or refuses what the firmware takes of its features.
    Features,
    /// A queue is missing or too small, or is not taken.
    Queue,
    /// What it states about itself makes no sense, or has changed.
    Shape,
}

impl fmt::Display for Problem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Stuck => "it does not finish its reset",
            Self::Features => "its features do not fit",
            Self::Queue => "a queue does not work",
            Self::Shape => "what it states makes no sense",
        })
    }
}

/// How far some work on a device is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub enum Progress {
    /// The device has to do something first.
    Waiting,
    /// It is done.
    Done,
    /// It cannot be done.
    Failed,
}

/// The kind of device behind some registers, if the firmware has a driver for it. `read` loads
/// a register.
pub fn kind(mut read: impl FnMut(u32) -> u32) -> Option<Kind> {
    let (magic, version) = (read(MAGIC), read(VERSION));
    lean_boot_device::kind(read(DEVICE), magic, version)
}

/// Tells a device that its interrupt was seen. The rings are looked at after this, so nothing is
/// missed, and what has caused the interrupt does not matter.
pub fn acknowledge(bus: &mut impl Bus) {
    bus.write(ACKNOWLEDGE, 3);
    bus.barrier();
}

/// Makes a device forget everything, and waits until it has let go of its memory.
///
/// # Errors
///
/// It does not.
pub fn reset(bus: &mut impl Bus) -> Result<(), Problem> {
    bus.write(STATUS, 0);
    let mut round = 0;
    while bus.read(STATUS) != 0 {
        if !bus.pause(round) {
            return Err(Problem::Stuck);
        }
        round = round.saturating_add(1);
    }
    bus.barrier();
    Ok(())
}

/// Resets a device and agrees on its features (section 3.1.1).
fn negotiate(bus: &mut impl Bus, kind: Kind) -> Result<Features, Problem> {
    reset(bus)?;
    bus.write(STATUS, SEEN);
    bus.write(STATUS, SEEN | DRIVER);
    let mut half = |i| {
        bus.write(OFFERED_HALF, i);
        u64::from(bus.read(OFFERED))
    };
    let offered = half(0) | half(1) << 32;
    let features = Features::of(kind, offered).ok_or(Problem::Features)?;
    for (i, half) in (0..).zip(features.halves()) {
        bus.write(TAKEN_HALF, i);
        bus.write(TAKEN, half);
    }
    bus.write(STATUS, SEEN | DRIVER | FEATURES);
    if bus.read(STATUS) & FEATURES == 0 {
        return Err(Problem::Features);
    }
    Ok(features)
}

/// Says that the driver is ready. The device can be used from here on.
fn begin(bus: &mut impl Bus) {
    bus.write(STATUS, SEEN | DRIVER | FEATURES | READY);
}

/// Reads some fields of the configuration, which are 32 bits each. The device may change them
/// meanwhile, and then they are read again.
fn configuration<const N: usize>(
    bus: &mut impl Bus,
    offsets: [u32; N],
) -> Result<[u32; N], Problem> {
    /// How often a device may change its configuration while it is read.
    const TRIES: u32 = 8;
    for _ in 0..TRIES {
        let before = bus.read(GENERATION);
        let values = offsets.map(|offset| bus.read(CONFIGURATION.saturating_add(offset)));
        if bus.read(GENERATION) == before {
            return Ok(values);
        }
    }
    Err(Problem::Shape)
}

/// Runs the setting up of a device. If it fails, the device is reset, so that it uses no memory.
fn set_up<B: Bus, T>(
    bus: &mut B,
    work: impl FnOnce(&mut B) -> Result<T, Problem>,
) -> Result<T, Problem> {
    let done = work(bus);
    if done.is_err() {
        let _ = reset(bus);
    }
    done
}

/// A queue in the memory that a device shares, with `W` words for the requests that it can have.
struct Ring<const W: usize = { words(REQUESTS) }> {
    queue: Queue<W>,
    /// Its number.
    number: u32,
    /// Where its page is in the area.
    at: u32,
}

impl<const W: usize> Ring<W> {
    /// Sets up a queue of a device in one page of its area, which holds zeros. The device is asked
    /// for interrupts when it is done with a request, or for none.
    fn start(bus: &mut impl Bus, number: u32, at: u32, interrupts: bool) -> Result<Self, Problem> {
        /// `VIRTQ_AVAIL_F_NO_INTERRUPT`.
        const NO_INTERRUPT: u16 = 1;
        bus.write(QUEUE, number);
        if bus.read(QUEUE_READY) != 0 {
            return Err(Problem::Queue);
        }
        let area = Buffer {
            start: bus.base(),
            length: bus.size().into(),
        };
        let queue = Queue::new(bus.read(QUEUE_MOST), area).ok_or(Problem::Queue)?;
        bus.write(QUEUE_SIZE, queue.size().into());
        for (register, part) in QUEUE_PARTS.into_iter().zip([0, AVAILABLE, USED]) {
            let address = address(bus, at.saturating_add(part));
            let [a, b, c, d, e, f, g, h] = address.to_le_bytes();
            bus.write(register, u32::from_le_bytes([a, b, c, d]));
            let high = u32::from_le_bytes([e, f, g, h]);
            bus.write(register.saturating_add(4), high);
        }
        if !interrupts {
            bus.store16(at.saturating_add(AVAILABLE), NO_INTERRUPT);
        }
        bus.write(QUEUE_READY, 1);
        if bus.read(QUEUE_READY) != 1 {
            return Err(Problem::Queue);
        }
        Ok(Self { queue, number, at })
    }

    /// Makes a request of buffers in the area, given by where they start and how long they are.
    /// The device may write to the last `writable` bytes. It sees the request, and is told by
    /// [`Self::notify`].
    fn send<const N: usize>(
        &mut self,
        bus: &mut impl Bus,
        buffers: [(u32, u32); N],
        writable: u32,
    ) -> Result<Made, Refusal> {
        let buffers = buffers.map(|(at, length)| Buffer {
            start: address(bus, at),
            length: length.into(),
        });
        let made = self.queue.submit(&buffers, writable.into())?;
        let mut at = self.at.saturating_add(u32::from(made.head) << 4);
        for word in made.descriptors.as_flattened().iter().take(N << 1) {
            bus.store64(at, *word);
            at = at.saturating_add(8);
        }
        let available = self.at.saturating_add(AVAILABLE);
        let place = entry(available, made.place, 1);
        bus.store16(place, made.head);
        // The device must not see the new index before what it stands for.
        bus.barrier();
        bus.store16(available.saturating_add(2), made.index);
        Ok(made)
    }

    /// Tells the device that there are new requests.
    fn notify(&self, bus: &mut impl Bus) {
        bus.barrier();
        bus.write(NOTIFY, self.number);
    }

    /// Looks at what the device has done. Each number is loaded once.
    fn receive(&mut self, bus: &mut impl Bus) -> Received {
        let used = self.at.saturating_add(USED);
        let index = bus.load16(used.saturating_add(2));
        // What the index stands for must not be older than it.
        bus.barrier();
        let entry = entry(used, self.queue.look(), 3);
        let descriptor = bus.load32(entry);
        let length = bus.load32(entry.saturating_add(4));
        self.queue.receive(index, descriptor, length)
    }
}

/// The address of an offset in the area.
fn address(bus: &impl Bus, at: u32) -> u64 {
    bus.base().saturating_add(at.into())
}

/// Where an entry of `1 << bits` bytes is in a ring, after its flags and its index.
fn entry(ring: u32, place: u16, bits: u32) -> u32 {
    ring.saturating_add(4)
        .saturating_add(u32::from(place) << bits)
}

// SPDX-License-Identifier: MIT
//! A device for tests on the host. It checks what the driver does, and can be told to break the
//! rules.
//!
//! It is always hostile in one way: a place in memory that the driver loads a second time, or a
//! field of the configuration, holds something else by then.

use std::collections::BTreeSet;
use std::vec::Vec;

use lean_boot_device::Kind;

use super::*;

/// Where the area is.
const BASE: u64 = 0x4400_0000;

/// What the device does wrong.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Wrong {
    /// Nothing.
    #[default]
    Nothing,
    /// It never answers.
    Silent,
    /// It names a request that it does not have.
    Stranger,
    /// It completes each request twice.
    Twice,
    /// It says that it wrote more than it may.
    TooMuch,
    /// It says that it wrote less than it was asked for.
    TooLittle,
    /// It says that it could not do it.
    Error,
    /// It writes anything anywhere in the area, from this seed.
    Wild(u64),
}

/// A queue as the registers describe it.
#[derive(Clone, Copy, Default)]
struct Registers {
    size: u32,
    ready: bool,
    parts: [u64; 3],
    /// How many requests the device has seen, and how many it has completed.
    seen: u16,
    used: u16,
}

/// The device.
pub(crate) struct Simulated {
    kind: Kind,
    pub(crate) offered: u64,
    /// The words of the configuration.
    pub(crate) configuration: [u32; 6],
    /// The most descriptors of a queue.
    pub(crate) most: u32,
    pub(crate) wrong: Wrong,
    /// Whether it waits for [`Self::work`] with its answers.
    pub(crate) slow: bool,
    /// How many looks at the status a reset takes.
    pub(crate) reset_takes: u32,
    /// The contents of the disk, or what came to the console, or the next random byte.
    pub(crate) data: Vec<u8>,
    /// What is typed at the console.
    pub(crate) typed: Vec<u8>,
    /// How often the driver has told of new requests, and how many there were.
    pub(crate) notified: u32,
    pub(crate) requests: u32,
    memory: Vec<u8>,
    queues: [Registers; 2],
    queue: usize,
    half: u32,
    taken: [u32; 2],
    status: u32,
    resetting: u32,
    generation: u32,
    /// How often the used ring's index was loaded, and what that number was when each place in
    /// memory was loaded last.
    looks: u32,
    loaded: Vec<u32>,
    /// Fields of the configuration that were read since its generation was.
    read: BTreeSet<u32>,
}

impl Simulated {
    /// A device that follows the rules.
    pub(crate) fn new(kind: Kind, area: u32) -> Self {
        Self {
            kind,
            offered: u64::MAX,
            configuration: [0; 6],
            most: 1024,
            wrong: Wrong::Nothing,
            slow: false,
            reset_takes: 0,
            data: Vec::new(),
            typed: Vec::new(),
            notified: 0,
            requests: 0,
            memory: std::vec![0x5a; area as usize],
            queues: [Registers::default(); 2],
            queue: 0,
            half: 0,
            taken: [0; 2],
            status: 0,
            resetting: 0,
            generation: 0,
            looks: 1,
            loaded: std::vec![0; area as usize],
            read: BTreeSet::new(),
        }
    }

    /// A disk with these contents.
    pub(crate) fn disk(data: Vec<u8>, block: u32) -> Self {
        let mut disk = Self::new(Kind::Disk, disk::AREA);
        let sectors = u32::try_from(data.len() / 512).unwrap();
        disk.configuration = [sectors, 0, u32::MAX, 0, 0, block];
        // Without `VIRTIO_BLK_F_RO`.
        disk.offered = !(1 << 5);
        disk.data = data;
        disk
    }

    /// Whether the driver has let the device use any memory.
    pub(crate) fn lives(&self) -> bool {
        self.queues.iter().any(|queue| queue.ready)
    }

    /// Whether a part of the area holds only zeros.
    pub(crate) fn is_clear(&self, at: usize, length: usize) -> bool {
        self.memory[at..at + length].iter().all(|&byte| byte == 0)
    }

    /// The bytes at an address of the area. The driver must never give any other.
    fn at(&mut self, address: u64, length: usize) -> &mut [u8] {
        let at = usize::try_from(address - BASE).unwrap();
        self.memory
            .get_mut(at..at + length)
            .expect("an address outside the area")
    }

    fn number(&mut self, address: u64, length: usize) -> u64 {
        let bytes = self.at(address, length);
        bytes
            .iter()
            .rev()
            .fold(0, |sum, &byte| sum << 8 | u64::from(byte))
    }

    /// Does all that was asked for.
    pub(crate) fn work(&mut self) {
        if let Wrong::Wild(seed) = &mut self.wrong {
            let mut next = |bound: usize| {
                *seed = seed
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                (*seed >> 33) as usize % bound
            };
            for _ in 0..next(6) {
                // Mostly in the used rings and what follows, with small numbers.
                let page = if self.kind == Kind::Console {
                    next(2) * 4096
                } else {
                    0
                };
                let at = page + 2048 + next(1200);
                self.memory[at] = if next(3) == 0 { next(256) } else { next(4) } as u8;
            }
            if next(3) == 0 {
                self.configuration[next(6)] = next(5000) as u32;
                self.generation += 1;
            }
        }
        for number in 0..2 {
            let queue = self.queues[number];
            if !queue.ready {
                continue;
            }
            let new = self.number(queue.parts[1] + 2, 2) as u16;
            while self.queues[number].seen != new {
                let input = self.kind == Kind::Console && number == 0;
                if self.wrong == Wrong::Silent || (input && self.typed.is_empty()) {
                    break;
                }
                self.request(number);
            }
        }
    }

    /// Does one request.
    fn request(&mut self, number: usize) {
        let queue = self.queues[number];
        let place = u64::from(queue.seen) % u64::from(queue.size);
        let head = self.number(queue.parts[1] + 4 + 2 * place, 2);
        self.queues[number].seen = queue.seen.wrapping_add(1);
        self.requests += 1;
        let (mut from, mut to, mut next) = (Vec::new(), Vec::new(), Some(head));
        while let Some(i) = next {
            assert!(i < u64::from(queue.size), "a descriptor that is not there");
            let at = queue.parts[0] + 16 * i;
            let (address, length) = (self.number(at, 8), self.number(at + 8, 4) as usize);
            let flags = self.number(at + 12, 2);
            self.at(address, length);
            if flags & 2 == 0 {
                assert!(to.is_empty(), "a buffer to read after one to write");
                from.extend_from_slice(self.at(address, length));
            } else {
                to.extend((0..length as u64).map(|i| address + i));
            }
            next = (flags & 1 == 1).then(|| self.number(at + 14, 2));
        }
        let answer = self.answer(number, &from, to.len());
        let written = answer.len();
        for (address, byte) in to.iter().zip(answer) {
            self.at(*address, 1)[0] = byte;
        }
        let (head, length) = match self.wrong {
            Wrong::Stranger => (head + 3, written),
            Wrong::TooMuch => (head, to.len() + 1),
            Wrong::TooLittle => (head, written.saturating_sub(1)),
            _ => (head, written),
        };
        for _ in 0..if self.wrong == Wrong::Twice { 2 } else { 1 } {
            let queue = &mut self.queues[number];
            let at = queue.parts[2] + 4 + 8 * (u64::from(queue.used) % u64::from(queue.size));
            queue.used = queue.used.wrapping_add(1);
            let (index, used) = (queue.parts[2] + 2, queue.used);
            let entry = head | (length as u64) << 32;
            self.at(at, 8).copy_from_slice(&entry.to_le_bytes());
            self.at(index, 2).copy_from_slice(&used.to_le_bytes());
        }
    }

    /// What the device writes for a request.
    fn answer(&mut self, number: usize, from: &[u8], room: usize) -> Vec<u8> {
        match self.kind {
            Kind::Entropy => {
                let count = room.min(200);
                (0..count)
                    .map(|_| {
                        self.data[0] = self.data[0].wrapping_mul(5).wrapping_add(1);
                        self.data[0]
                    })
                    .collect()
            }
            Kind::Console if number == 0 => {
                let count = room.min(self.typed.len());
                self.typed.drain(..count).collect()
            }
            Kind::Console => {
                self.data.extend_from_slice(from);
                Vec::new()
            }
            Kind::Disk => {
                let sector = u64::from_le_bytes(from[8..16].try_into().unwrap());
                // A wild device may have changed the header itself.
                let wild = matches!(self.wrong, Wrong::Wild(_));
                let (sector, sort) = if wild { (0, 0) } else { (sector, from[0]) };
                let start = usize::try_from(sector).unwrap() * 512;
                let mut answer = Vec::new();
                match sort {
                    0 if wild => answer.resize(room - 1, 1),
                    0 => answer.extend_from_slice(&self.data[start..start + room - 1]),
                    1 => self.data[start..start + from.len() - 16].copy_from_slice(&from[16..]),
                    4 => {}
                    _ => panic!("a request of another type"),
                }
                assert!(room > answer.len(), "no room for the status");
                answer.push(if self.wrong == Wrong::Error { 1 } else { 0 });
                answer
            }
        }
    }

    /// The bytes that the driver loads, or others if it has loaded them before.
    fn load(&mut self, at: u32, length: u32) -> u64 {
        let places = &mut self.loaded[at as usize..(at + length) as usize];
        let changed = places.contains(&self.looks);
        places.fill(self.looks);
        let value = self.number(BASE + u64::from(at), length as usize);
        if changed {
            value ^ 0x0101_0101_0101_0101 >> (64 - 8 * length)
        } else {
            value
        }
    }
}

impl Simulated {
    /// Puts bytes into the area.
    fn bytes(&mut self, at: u32, from: &[u8]) {
        self.at(BASE + u64::from(at), from.len())
            .copy_from_slice(from);
    }
}

impl Bus for Simulated {
    fn read(&mut self, register: u32) -> u32 {
        let queue = &self.queues[self.queue];
        match register {
            MAGIC => 0x7472_6976,
            VERSION => 2,
            DEVICE => self.kind as u32,
            OFFERED => (self.offered >> (32 * self.half)) as u32,
            QUEUE_MOST => self.most,
            QUEUE_READY => queue.ready.into(),
            STATUS if self.resetting != 0 => {
                self.resetting -= 1;
                1
            }
            STATUS => self.status,
            GENERATION => {
                self.read.clear();
                self.generation
            }
            CONFIGURATION.. => {
                let again = !self.read.insert(register);
                let value = self.configuration[(register - CONFIGURATION) as usize / 4];
                if again { !value } else { value }
            }
            _ => panic!("the driver has no business with register {register:#x}"),
        }
    }

    fn write(&mut self, register: u32, value: u32) {
        let queue = &mut self.queues[self.queue];
        match register {
            OFFERED_HALF | TAKEN_HALF => self.half = value,
            TAKEN => {
                let offered = (self.offered >> (32 * self.half)) as u32;
                assert_eq!(value & !offered, 0, "a feature that is not offered");
                self.taken[self.half as usize] = value;
            }
            QUEUE => self.queue = value as usize,
            QUEUE_SIZE => {
                assert!(value.is_power_of_two() && value <= self.most);
                queue.size = value;
            }
            QUEUE_READY => queue.ready = value == 1,
            NOTIFY => {
                assert_eq!(self.status & READY, READY, "told before it was ready");
                self.notified += 1;
                if !self.slow {
                    self.work();
                }
            }
            ACKNOWLEDGE => assert_eq!(value & !3, 0),
            STATUS if value == 0 => {
                self.queues = [Registers::default(); 2];
                (self.status, self.resetting) = (0, self.reset_takes);
            }
            STATUS => {
                assert_eq!(
                    self.status & !value,
                    0,
                    "a bit of the status was taken back"
                );
                self.status = value;
            }
            0x80..=0xa4 => {
                let part = &mut queue.parts[(register as usize - 0x80) / 16];
                *part = if register.is_multiple_of(16) {
                    value.into()
                } else {
                    *part | u64::from(value) << 32
                };
            }
            _ => panic!("the driver has no business with register {register:#x}"),
        }
    }

    fn base(&self) -> u64 {
        BASE
    }

    fn size(&self) -> u32 {
        self.memory.len() as u32
    }

    fn load8(&mut self, at: u32) -> u8 {
        self.load(at, 1) as u8
    }

    fn load16(&mut self, at: u32) -> u16 {
        // Only the index of a used ring is loaded so, and each look begins with it.
        self.looks += 1;
        self.load(at, 2) as u16
    }

    fn load32(&mut self, at: u32) -> u32 {
        self.load(at, 4) as u32
    }

    fn load64(&mut self, at: u32) -> u64 {
        self.load(at, 8)
    }

    fn store8(&mut self, at: u32, value: u8) {
        self.bytes(at, &[value]);
    }

    fn store16(&mut self, at: u32, value: u16) {
        self.bytes(at, &value.to_le_bytes());
    }

    fn store64(&mut self, at: u32, value: u64) {
        self.bytes(at, &value.to_le_bytes());
    }

    fn clear(&mut self, at: u32, length: u32) {
        self.at(BASE + u64::from(at), length as usize).fill(0);
    }

    fn barrier(&mut self) {}

    fn pause(&mut self, round: u32) -> bool {
        round < 5
    }
}

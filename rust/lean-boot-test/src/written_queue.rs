// SPDX-License-Identifier: MIT
//! The virtio queue written directly in Rust. It exists only to be compared with the proved
//! one, in answers and in instructions; nothing else may use it.

use lean_boot_queue::{BUFFERS, Buffer, Made, Received, Refusal};

use crate::queue::{Calls, Queues, replayed};

/// A pending request.
#[derive(Clone, Copy)]
struct Request {
    ticket: u64,
    writable: u64,
}

/// The queue.
pub(crate) struct Ring<const N: usize> {
    memory: Buffer,
    size: u16,
    slots: [Option<Request>; N],
    next: u64,
    seen: u16,
    made: u16,
    broken: bool,
}

impl<const N: usize> Ring<N> {
    fn new(offered: u32, memory: Buffer) -> Option<Self> {
        memory.start.checked_add(memory.length)?;
        let size = if offered < 4 { 0 } else { offered.min(64) };
        Some(Self {
            memory,
            size: u16::try_from(size)
                .ok()?
                .checked_ilog2()
                .map(|bits| 1 << bits)?,
            slots: [None; N],
            next: 1,
            seen: 0,
            made: 0,
            broken: false,
        })
    }

    const fn size(&self) -> u16 {
        self.size
    }

    const fn seen(&self) -> u16 {
        self.seen
    }

    fn look(&self) -> u16 {
        self.seen.checked_rem(self.size).unwrap_or(0)
    }

    /// Whether the device may have all of these buffers.
    fn allows(&self, buffers: &[Buffer], writable: u64) -> Option<()> {
        let end = self.memory.start.checked_add(self.memory.length)?;
        if buffers.is_empty() || buffers.len() > BUFFERS {
            return None;
        }
        let mut left = writable;
        for buffer in buffers.iter().rev() {
            let last = buffer.start.checked_add(buffer.length)?;
            if buffer.length == 0 || buffer.start < self.memory.start || last > end {
                return None;
            }
            if left != 0 {
                left = left.checked_sub(buffer.length)?;
            }
        }
        let total = buffers
            .iter()
            .try_fold(0_u64, |sum, b| sum.checked_add(b.length))?;
        (left == 0 && u32::try_from(total).is_ok()).then_some(())
    }

    fn submit(&mut self, buffers: &[Buffer], writable: u64) -> Result<Made, Refusal> {
        if self.broken {
            return Err(Refusal::Broken);
        }
        self.allows(buffers, writable).ok_or(Refusal::Forbidden)?;
        let usable = usize::from(self.size) / BUFFERS;
        let mut slots = self.slots.iter_mut().take(usable);
        let (slot, free) = loop {
            let place = slots.len();
            let slot = slots.next().ok_or(Refusal::Full)?;
            if slot.is_none() {
                break (usable.min(N).wrapping_sub(place), slot);
            }
        };
        let ticket = self.next;
        *free = Some(Request { ticket, writable });
        self.next = ticket.checked_add(1).ok_or(Refusal::Full)?;
        let slot = u16::try_from(slot).unwrap_or(0);
        let head = slot.wrapping_mul(3);
        let mut descriptors = [[0; 2]; BUFFERS];
        let mut rest: u64 = buffers.iter().map(|b| b.length).fold(0, u64::wrapping_add);
        let mut left = buffers.len();
        let mut number = u64::from(head);
        for (words, buffer) in descriptors.iter_mut().zip(buffers) {
            left = left.wrapping_sub(1);
            number = number.wrapping_add(1);
            let (follows, next) = if left == 0 { (0, 0) } else { (1, number) };
            let flags = follows | if rest <= writable { 2 } else { 0 };
            *words = [buffer.start, buffer.length | flags << 32 | next << 48];
            rest = rest.wrapping_sub(buffer.length);
        }
        let place = self.made.checked_rem(self.size).unwrap_or(0);
        self.made = self.made.wrapping_add(1);
        Ok(Made {
            ticket,
            slot,
            head,
            descriptors,
            place,
            index: self.made,
        })
    }

    fn receive(&mut self, index: u16, descriptor: u32, length: u32) -> Received {
        if self.broken {
            return Received::Broken;
        }
        if index == self.seen {
            return Received::Nothing;
        }
        let place = usize::try_from(descriptor / 3).unwrap_or(usize::MAX);
        let slot = self
            .slots
            .get_mut(place)
            .filter(|_| descriptor.is_multiple_of(3));
        if let Some(slot) = slot
            && let Some(request) = *slot
            && u64::from(length) <= request.writable
        {
            *slot = None;
            self.seen = self.seen.wrapping_add(1);
            return Received::Done {
                ticket: request.ticket,
                slot: u16::try_from(place).unwrap_or(0),
                length,
            };
        }
        self.broken = true;
        Received::Broken
    }
}

/// The queue written in Rust.
pub(crate) struct Written;

impl Queues for Written {
    type Queue<const W: usize, const N: usize> = Ring<N>;
}

replayed!(Ring);

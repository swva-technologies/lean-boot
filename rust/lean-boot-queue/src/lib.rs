// SPDX-License-Identifier: MIT
//! The driver's side of a virtio queue.
//!
//! The queue is kept by Lean code, `LeanBoot.Core.Virtqueue`, that `build.rs` compiles and
//! links. It is proved to do what `LeanBoot.Spec.Virtqueue` says, and so to keep every promise
//! of `LeanBoot.Virtqueue.Promise`: whatever a backend writes, only a request that was made and
//! has not completed can complete, once, with no more bytes than the device was allowed to
//! write. This crate decides nothing: it holds the words of the queue and gives the answers
//! types.
//!
//! Neither touches the memory that the backend can reach. The caller stores what [`Made`] says,
//! and reads each number for [`Queue::receive`] once.

#![no_std]
#![allow(unsafe_code)]

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// Words the core keeps for itself, before those of the requests.
const OWN: usize = 32;
/// Words of one request.
const EACH: usize = 8;
/// How many requests a queue of the largest size, 64 descriptors, can have pending.
pub const REQUESTS: usize = 21;
/// The most buffers of a request, and the descriptors that each has.
pub const BUFFERS: usize = 3;

/// How many words a queue with room for this many requests needs.
#[must_use]
pub const fn words(requests: usize) -> usize {
    OWN.saturating_add(EACH.saturating_mul(requests))
}

/// Some bytes of memory that the device may use.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Buffer {
    /// The address of the first.
    pub start: u64,
    /// How many there are.
    pub length: u64,
}

/// Why a request is refused. Nothing has changed then.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// A buffer is not in the memory that was given to the queue, or the numbers make no sense.
    Forbidden,
    /// There is no room for another request.
    Full,
    /// The backend has broken the rules, and is not believed any more.
    Broken,
}

/// A request that was made, and what to store in the rings for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Made {
    /// A number that no other request of this queue ever has.
    pub ticket: u64,
    /// Its slot. No other pending request has the same.
    pub slot: u16,
    /// Its first descriptor. The others come right after it.
    pub head: u16,
    /// What to store in its descriptors, as little-endian words.
    pub descriptors: [[u64; 2]; BUFFERS],
    /// Where in the available ring `head` goes.
    pub place: u16,
    /// The new index of the available ring.
    pub index: u16,
}

/// What came of a look at the used ring.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Received {
    /// Nothing new.
    Nothing,
    /// A request is completed. It will not be again.
    Done {
        /// Its number.
        ticket: u64,
        /// Its slot, which is free now.
        slot: u16,
        /// How many bytes the device says it wrote. Never more than it was allowed to.
        length: u32,
    },
    /// The backend has broken the rules, now or before.
    Broken,
}

/// A queue.
#[derive(Clone, Debug)]
pub struct Queue<const W: usize = { words(REQUESTS) }>([u64; W]);

// Each call below keeps these promises, which its `SAFETY` comment refers to.
//
// The core touches only the `W` words, of which there are 32 or more, and any of its calls
// may be made on any words. Both facts are proved in Lean. It keeps no pointer, and nobody
// else can reach the words meanwhile.

impl<const W: usize> Queue<W> {
    /// A queue of a device that has at most this many descriptors, for buffers in this memory.
    /// `None` if a request of three buffers would never fit, or the memory makes no sense.
    #[must_use]
    pub fn new(offered: u32, memory: Buffer) -> Option<Self> {
        let mut queue = Self([0; W]);
        let (w, p) = queue.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe {
            linked::lean_boot_queue_start(w, offered.into(), memory.start, memory.length, p);
        }
        (queue.read::<0>() == 0).then_some(queue)
    }

    /// How many words there are, and a pointer to them. There are always enough for the core.
    fn give(&mut self) -> (u64, *mut u64) {
        const {
            assert!(OWN <= W && size_of::<usize>() == size_of::<u64>());
        }
        (W as u64, self.0.as_mut_ptr())
    }

    /// One of the first words.
    const fn read<const I: usize>(&self) -> u64 {
        const {
            assert!(I < OWN && OWN <= W);
        }
        #[allow(clippy::indexing_slicing)]
        self.0[I]
    }

    /// One of them that is always below 2^16.
    #[allow(clippy::cast_possible_truncation)]
    const fn short<const I: usize>(&self) -> u16 {
        (self.read::<I>() & 0xffff) as u16
    }

    /// How many descriptors the queue has.
    #[must_use]
    pub const fn size(&self) -> u16 {
        self.short::<9>()
    }

    /// The index of the used ring, if there is no new completion.
    #[must_use]
    pub const fn seen(&self) -> u16 {
        self.short::<4>()
    }

    /// Where in the used ring the next completion will be.
    #[must_use]
    pub const fn look(&self) -> u16 {
        self.short::<11>()
    }

    /// Makes a request of these buffers. The device may write to the last `writable` bytes of
    /// them, which must be whole buffers.
    ///
    /// # Errors
    ///
    /// The request is refused.
    pub fn submit(&mut self, buffers: &[Buffer], writable: u64) -> Result<Made, Refusal> {
        let mut list = [Buffer::default(); BUFFERS];
        for (to, from) in list.iter_mut().zip(buffers) {
            *to = *from;
        }
        let [a, b, c] = list;
        let n = buffers.len() as u64;
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe {
            linked::lean_boot_queue_submit(
                w, n, a.start, a.length, b.start, b.length, c.start, c.length, writable, p,
            );
        }
        match self.read::<0>() {
            0 => Ok(Made {
                ticket: self.read::<1>(),
                slot: self.short::<2>(),
                head: self.short::<2>().wrapping_mul(3),
                descriptors: [
                    [self.read::<16>(), self.read::<17>()],
                    [self.read::<18>(), self.read::<19>()],
                    [self.read::<20>(), self.read::<21>()],
                ],
                place: self.short::<12>(),
                index: self.short::<5>(),
            }),
            2 => Err(Refusal::Forbidden),
            3 => Err(Refusal::Full),
            _ => Err(Refusal::Broken),
        }
    }

    /// Takes what the backend wrote: the used ring's index, and the two numbers of the entry at
    /// [`Self::look`]. Each was read once. They can be anything.
    pub fn receive(&mut self, index: u16, descriptor: u32, length: u32) -> Received {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe {
            linked::lean_boot_queue_receive(w, index.into(), descriptor.into(), length.into(), p);
        }
        match (self.read::<0>(), u32::try_from(self.read::<13>())) {
            (0, Ok(length)) => Received::Done {
                ticket: self.read::<1>(),
                slot: self.short::<2>(),
                length,
            },
            (1, _) => Received::Nothing,
            _ => Received::Broken,
        }
    }
}

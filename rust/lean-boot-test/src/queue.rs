// SPDX-License-Identifier: MIT
//! Replays the vectors that `QueueVectors.lean` prints: the lives of virtio queues, with the
//! specification's answer to each call.

use lean_boot_queue::{BUFFERS, Buffer, Made, Queue, REQUESTS, Received, Refusal, words};

use crate::replay::{Failure, Numbers};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/queue.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 9_000;

/// The calls on a queue.
pub(crate) trait Calls: Sized {
    /// A queue for buffers in this memory.
    fn new(offered: u32, memory: Buffer) -> Option<Self>;
    /// How many descriptors it has.
    fn size(&self) -> u16;
    /// How many completions there were.
    fn seen(&self) -> u16;
    /// Where the next one will be.
    fn look(&self) -> u16;
    /// Makes a request.
    fn submit(&mut self, buffers: &[Buffer], writable: u64) -> Result<Made, Refusal>;
    /// Takes what a backend wrote.
    fn receive(&mut self, index: u16, descriptor: u32, length: u32) -> Received;
}

/// Makes a queue's own functions those of the trait.
macro_rules! replayed {
    ($queue:ident) => {
        impl<const N: usize> Calls for $queue<N> {
            fn new(offered: u32, memory: Buffer) -> Option<Self> {
                Self::new(offered, memory)
            }
            fn size(&self) -> u16 {
                Self::size(self)
            }
            fn seen(&self) -> u16 {
                Self::seen(self)
            }
            fn look(&self) -> u16 {
                Self::look(self)
            }
            fn submit(&mut self, buffers: &[Buffer], writable: u64) -> Result<Made, Refusal> {
                Self::submit(self, buffers, writable)
            }
            fn receive(&mut self, index: u16, descriptor: u32, length: u32) -> Received {
                Self::receive(self, index, descriptor, length)
            }
        }
    };
}
pub(crate) use replayed;

replayed!(Queue);

/// A sort of queue to replay.
pub(crate) trait Queues {
    /// A queue with room for `N` requests, which take `W` words.
    type Queue<const W: usize, const N: usize>: Calls;
}

/// The linked queue.
pub(crate) struct Linked;

impl Queues for Linked {
    type Queue<const W: usize, const N: usize> = Queue<W>;
}

/// Compares a queue's answers with the specification's. Returns how many agreed.
pub(crate) fn replay<Q: Queues>() -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let mut agreed = 0;
    loop {
        match vectors.next::<u64>()? {
            0 => {}
            7 => break,
            _ => return Err(Failure::Malformed),
        }
        match vectors.next::<usize>()? {
            1 => live::<Q::Queue<{ words(1) }, 1>>(&mut vectors, &mut agreed)?,
            6 => live::<Q::Queue<{ words(6) }, 6>>(&mut vectors, &mut agreed)?,
            REQUESTS => {
                live::<Q::Queue<{ words(REQUESTS) }, REQUESTS>>(&mut vectors, &mut agreed)?;
            }
            _ => return Err(Failure::Malformed),
        }
    }
    if agreed < FEWEST || vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}

/// Replays one life.
fn live<Q: Calls>(vectors: &mut Numbers, agreed: &mut usize) -> Result<(), Failure> {
    let offered = vectors.next()?;
    let memory = Buffer {
        start: vectors.next()?,
        length: vectors.next()?,
    };
    let queue = Q::new(offered, memory);
    let size: u16 = vectors.next()?;
    if queue.as_ref().map_or(0, Q::size) != size {
        return Err(Failure::Differs(*agreed));
    }
    let Some(mut queue) = queue else {
        return match vectors.next::<u64>()? {
            6 => Ok(()),
            _ => Err(Failure::Malformed),
        };
    };
    loop {
        let same = match vectors.next::<u64>()? {
            1 => submit(&mut queue, vectors)?,
            2 => {
                let claim = (vectors.next()?, vectors.next()?, vectors.next()?);
                let answer = queue.receive(claim.0, claim.1, claim.2);
                answer
                    == match vectors.next::<u64>()? {
                        0 => Received::Done {
                            ticket: vectors.next()?,
                            slot: vectors.next()?,
                            length: vectors.next()?,
                        },
                        1 => Received::Nothing,
                        _ => Received::Broken,
                    }
            }
            // Many requests that complete at once.
            5 => {
                let one = Buffer {
                    length: 1,
                    ..memory
                };
                for _ in 0..vectors.next::<u32>()? {
                    let made = queue.submit(&[one], 0);
                    let index = made.map_or(0, |made| made.index);
                    queue.receive(index, 0, 0);
                }
                continue;
            }
            6 => return Ok(()),
            _ => return Err(Failure::Malformed),
        };
        let shown: [u16; 2] = [vectors.next()?, vectors.next()?];
        if !same || [queue.seen(), queue.look()] != shown {
            return Err(Failure::Differs(*agreed));
        }
        *agreed = agreed.saturating_add(1);
    }
}

/// Makes a request, and says whether the answer is the specification's.
fn submit(queue: &mut impl Calls, vectors: &mut Numbers) -> Result<bool, Failure> {
    let mut buffers = [Buffer::default(); BUFFERS + 1];
    let count: usize = vectors.next()?;
    let buffers = buffers.get_mut(..count).ok_or(Failure::Malformed)?;
    for buffer in &mut *buffers {
        buffer.start = vectors.next()?;
        buffer.length = vectors.next()?;
    }
    let answer = queue.submit(buffers, vectors.next()?);
    Ok(answer
        == match vectors.next::<u64>()? {
            0 => {
                let ticket = vectors.next()?;
                let slot: u16 = vectors.next()?;
                let mut descriptors = [[0; 2]; BUFFERS];
                for word in descriptors.as_flattened_mut() {
                    *word = vectors.next()?;
                }
                Ok(Made {
                    ticket,
                    slot,
                    head: slot.wrapping_mul(3),
                    descriptors,
                    place: vectors.next()?,
                    index: vectors.next()?,
                })
            }
            2 => Err(Refusal::Forbidden),
            3 => Err(Refusal::Full),
            _ => Err(Refusal::Broken),
        })
}

// SPDX-License-Identifier: MIT
//! The reader of partition tables and the CRC-32 written directly in Rust. They exist only to be
//! compared with the proved ones, in answers and in instructions; nothing else may use them.

use lean_boot_partition::{Partition, Refusal, words};

use crate::partitions::{Found, Question, Read, Tables};

/// The reader written in Rust.
pub(crate) struct Written;

/// What four more bits do to a checksum, by its low four bits.
const STEPS: [u32; 16] = steps();

#[allow(clippy::indexing_slicing, clippy::arithmetic_side_effects)]
const fn steps() -> [u32; 16] {
    let mut steps = [0; 16];
    let mut i = 0;
    while i < 16 {
        let mut sum = i;
        let mut bit = 0;
        while bit < 4 {
            sum = if sum & 1 == 1 {
                sum >> 1 ^ 0xedb8_8320
            } else {
                sum >> 1
            };
            bit += 1;
        }
        steps[i as usize] = sum;
        i += 1;
    }
    steps
}

/// A little-endian number of `N` bytes. A byte outside counts as 0.
fn number<const N: usize>(bytes: &[u8], at: usize) -> u64 {
    let bytes = bytes.get(at..).unwrap_or_default();
    let mut number = [0; 8];
    for (to, from) in number.iter_mut().zip(bytes.iter().take(N)) {
        *to = *from;
    }
    u64::from_le_bytes(number)
}

fn field(at: usize, more: usize) -> usize {
    at.saturating_add(more)
}

/// Adds a partition, if it is where one may be.
fn add(
    found: &mut Found,
    (low, high): (u64, u64),
    (first, end): (u64, u64),
    number: usize,
    signature: [u8; 16],
) -> Result<(), Refusal> {
    let apart = |p: &Partition| end <= p.first || p.first.saturating_add(p.blocks) <= first;
    let good = low <= first && first < end && end <= high;
    if !good || !found.iter().flatten().all(apart) {
        return Err(Refusal::Refused);
    }
    let place = found.iter_mut().find(|p| p.is_none());
    *place.ok_or(Refusal::Refused)? = Some(Partition {
        number: u32::try_from(number.saturating_add(1)).unwrap_or(0),
        first,
        blocks: end.saturating_sub(first),
        signature,
    });
    Ok(())
}

impl Tables for Written {
    fn sum(pieces: &[&[u8]]) -> u32 {
        // Four bits are always the number of a step.
        let four = |sum: u32| sum >> 4 ^ STEPS.get((sum & 15) as usize).copied().unwrap_or(0);
        !pieces.iter().fold(!0, |sum, bytes| {
            let next = |sum, &byte: &u8| four(four(sum ^ u32::from(byte)));
            bytes.iter().fold(sum, next)
        })
    }

    fn header_size(block: &[u8]) -> Option<usize> {
        let size = usize::try_from(number::<4>(block, 12)).ok()?;
        let good = block.starts_with(b"EFI PART") && (92..=block.len()).contains(&size);
        good.then_some(size)
    }

    fn gpt<const W: usize>(block: &[u8], entries: &[u8], q: Question) -> Result<Read, Refusal> {
        let [first, second] = q.sums;
        let (count, each) = (number::<4>(block, 80), number::<4>(block, 84));
        let stated = number::<4>(block, 16) == first.into() && number::<8>(block, 24) == q.lba;
        if Self::header_size(block).is_none() || !stated || each < 128 {
            return Err(Refusal::Invalid);
        }
        let room = W.saturating_sub(words(0)) >> 2;
        let size = usize::try_from(each).unwrap_or(0);
        let count = usize::try_from(count).unwrap_or(usize::MAX);
        if room < count || 512 < size {
            return Err(Refusal::Refused);
        }
        let last = number::<8>(block, 48).checked_add(1);
        let range = (
            number::<8>(block, 40),
            last.map_or(q.blocks, |l| l.min(q.blocks)),
        );
        let bytes = count.saturating_mul(size);
        let list = || {
            if entries.len() != bytes || number::<4>(block, 88) != second.into() {
                return Err(Refusal::Invalid);
            }
            let mut found = [None; _];
            for (i, entry) in entries.chunks_exact(size).enumerate() {
                if entry.iter().take(16).all(|byte| *byte == 0) {
                    continue;
                }
                let end = number::<8>(entry, 40).checked_add(1);
                let place = (number::<8>(entry, 32), end.ok_or(Refusal::Refused)?);
                let id = entry.get(16..).and_then(<[u8]>::first_chunk);
                add(&mut found, range, place, i, *id.ok_or(Refusal::Refused)?)?;
            }
            Ok(found)
        };
        Ok((number::<8>(block, 72), bytes as u64, list()))
    }

    fn mbr<const W: usize>(block: &[u8], blocks: u64) -> Result<Found, Refusal> {
        let entry = |i: usize| {
            let at = field(446, i.saturating_mul(16));
            let kind = number::<1>(block, field(at, 4));
            (
                kind,
                number::<4>(block, field(at, 8)),
                number::<4>(block, field(at, 12)),
            )
        };
        let used = |&(kind, _, count): &(u64, u64, u64)| kind != 0 && count != 0;
        let entries = [0, 1, 2, 3].map(entry);
        let gpt = entries.iter().any(|&(kind, ..)| kind == 0xee);
        if number::<2>(block, 510) != 0xaa55 || gpt || !entries.iter().any(used) {
            return Err(Refusal::Invalid);
        }
        if W < words(4) {
            return Err(Refusal::Refused);
        }
        let mut signature = [0; 16];
        let id = block.get(440..444).unwrap_or_default();
        for (to, from) in signature.iter_mut().zip(id) {
            *to = *from;
        }
        let mut found = [None; _];
        for (i, (_, first, count)) in entries.iter().enumerate().filter(|(_, e)| used(e)) {
            let place = (*first, first.saturating_add(*count));
            add(&mut found, (0, blocks), place, i, signature)?;
        }
        Ok(found)
    }
}

// SPDX-License-Identifier: MIT
//! Replays the vectors that `PartitionVectors.lean` prints: partition tables, corrupted ones, and
//! the specification's answers. The checksums of the tables are compared too.

use lean_boot_partition::{Header, Partition, Refusal, Table, words};

use crate::replay::{Failure, Numbers};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/partitions.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 4000;
/// The most bytes of the entries.
const BYTES: usize = 1024;
/// The most partitions that are found.
const FOUND: usize = 8;

/// The partitions that were found, up to [`FOUND`] of them.
pub(crate) type Found = [Option<Partition>; FOUND];

/// What is asked of a GPT: the blocks of the disk, the block of the header, and the checksums that
/// its two parts are said to have.
#[derive(Clone, Copy)]
pub(crate) struct Question {
    pub(crate) blocks: u64,
    pub(crate) lba: u64,
    pub(crate) sums: [u32; 2],
}

/// Where the entries start and how many bytes they have, and then what they list.
pub(crate) type Read = (u64, u64, Result<Found, Refusal>);

/// A reader of tables to replay.
pub(crate) trait Tables {
    /// The CRC-32 of some pieces.
    fn sum(pieces: &[&[u8]]) -> u32;
    /// Over how many bytes a header has its checksum.
    fn header_size(block: &[u8]) -> Option<usize>;
    /// Reads a GPT.
    fn gpt<const W: usize>(block: &[u8], entries: &[u8], q: Question) -> Result<Read, Refusal>;
    /// Reads an MBR.
    fn mbr<const W: usize>(block: &[u8], blocks: u64) -> Result<Found, Refusal>;
}

/// The linked reader.
pub(crate) struct Linked;

fn found(table: &Table<'_>) -> Found {
    let mut found = [None; FOUND];
    for (to, from) in found.iter_mut().zip(table.partitions()) {
        *to = Some(from);
    }
    found
}

impl Tables for Linked {
    fn sum(pieces: &[&[u8]]) -> u32 {
        lean_boot_crc32::of_all(pieces)
    }

    fn header_size(block: &[u8]) -> Option<usize> {
        lean_boot_partition::header_size(block)
    }

    fn gpt<const W: usize>(block: &[u8], entries: &[u8], q: Question) -> Result<Read, Refusal> {
        // What the words held before must not matter.
        let mut words = [0x5a5a_5a5a_5a5a_5a5a; W];
        let [first, second] = q.sums;
        let header = Header::read(block, q.blocks, q.lba, first, &mut words)?;
        let (place, bytes) = (header.first(), header.bytes());
        let table = header.entries(entries, second);
        Ok((place, bytes, table.map(|table| found(&table))))
    }

    fn mbr<const W: usize>(block: &[u8], blocks: u64) -> Result<Found, Refusal> {
        let mut words = [0x5a5a_5a5a_5a5a_5a5a; W];
        lean_boot_partition::mbr(block, blocks, &mut words).map(|table| found(&table))
    }
}

/// Bytes of the vectors.
pub(crate) struct Block<const N: usize> {
    bytes: [u8; N],
    size: usize,
}

impl<const N: usize> Block<N> {
    /// Reads how many there are, and then them.
    pub(crate) fn read(vectors: &mut Numbers) -> Result<Self, Failure> {
        let mut block = Self {
            bytes: [0; N],
            size: vectors.next()?,
        };
        let bytes = block.bytes.get_mut(..block.size);
        for byte in bytes.ok_or(Failure::Malformed)? {
            *byte = vectors.next()?;
        }
        Ok(block)
    }

    /// The bytes.
    pub(crate) fn get(&self) -> &[u8] {
        self.bytes.get(..self.size).unwrap_or_default()
    }

    /// Does something while some bytes are changed as the vectors say.
    pub(crate) fn changed<T>(
        &mut self,
        vectors: &mut Numbers,
        work: impl FnOnce(&[u8], &mut Numbers) -> Result<T, Failure>,
    ) -> Result<T, Failure> {
        const MOST: usize = 4;
        let mut before = [None; MOST];
        let count: usize = vectors.next()?;
        for old in before.get_mut(..count).ok_or(Failure::Malformed)? {
            let at: usize = vectors.next()?;
            let bytes = self.bytes.get_mut(..self.size);
            let place = bytes.and_then(|bytes| bytes.get_mut(at));
            let place = place.ok_or(Failure::Malformed)?;
            *old = Some((at, core::mem::replace(place, vectors.next()?)));
        }
        let done = work(self.get(), vectors);
        for (at, old) in before.into_iter().rev().flatten() {
            if let Some(place) = self.bytes.get_mut(at) {
                *place = old;
            }
        }
        done
    }
}

/// Whether what was listed is the next answer of the vectors.
fn lists(answer: Result<Found, Refusal>, vectors: &mut Numbers) -> Result<bool, Failure> {
    match vectors.next::<u64>()? {
        0 => {}
        1 => return Ok(answer == Err(Refusal::Invalid)),
        2 => return Ok(answer == Err(Refusal::Refused)),
        _ => return Err(Failure::Malformed),
    }
    let mut expected = [None; FOUND];
    let count: usize = vectors.next()?;
    for place in expected.get_mut(..count).ok_or(Failure::Malformed)? {
        let (number, first, blocks) = (vectors.next()?, vectors.next()?, vectors.next()?);
        let [low, high]: [u64; 2] = [vectors.next()?, vectors.next()?];
        *place = Some(Partition {
            number,
            first,
            blocks,
            signature: (u128::from(high) << 64 | u128::from(low)).to_le_bytes(),
        });
    }
    Ok(answer == Ok(expected))
}

/// The first GPT of the vectors: its header and its entries.
#[cfg(target_os = "none")]
pub(crate) fn first() -> Result<(Block<512>, Block<BYTES>), Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let header = Block::read(&mut vectors)?;
    Ok((header, Block::read(&mut vectors)?))
}

/// A GPT, with its changes made.
fn gpt<T: Tables>(block: &[u8], entries: &[u8], vectors: &mut Numbers) -> Result<bool, Failure> {
    let size: usize = vectors.next()?;
    let entries = entries.get(..size).ok_or(Failure::Malformed)?;
    let (blocks, lba, room) = (vectors.next()?, vectors.next()?, vectors.next()?);
    let sums = [vectors.next()?, vectors.next()?];
    let question = Question { blocks, lba, sums };
    let stated: usize = vectors.next()?;
    let size = T::header_size(block);
    let mut same = size.unwrap_or(0) == stated;
    // A block that is no header has a checksum in the vectors too, over fewer bytes.
    let summed = block.get(20..size.unwrap_or(20)).unwrap_or_default();
    let start = block.first_chunk::<16>().ok_or(Failure::Malformed)?;
    same &= T::sum(&[start, &[0; 4], summed]) == vectors.next()?;
    same &= T::sum(&[entries]) == vectors.next()?;
    let answer = match room {
        8 => T::gpt::<{ words(8) }>(block, entries, question),
        6 => T::gpt::<{ words(6) }>(block, entries, question),
        3 => T::gpt::<{ words(3) }>(block, entries, question),
        0 => T::gpt::<{ words(0) }>(block, entries, question),
        _ => return Err(Failure::Malformed),
    };
    match vectors.next::<u64>()? {
        0 => {
            let (first, bytes) = (vectors.next()?, vectors.next()?);
            let place = answer.as_ref().map(|&(first, bytes, _)| (first, bytes));
            same &= place == Ok((first, bytes));
            let listed = answer.and_then(|(_, _, listed)| listed);
            Ok(lists(listed, vectors)? && same)
        }
        1 => Ok(same && matches!(answer, Err(Refusal::Invalid))),
        2 => Ok(same && matches!(answer, Err(Refusal::Refused))),
        _ => Err(Failure::Malformed),
    }
}

/// Compares a reader's answers with the specification's. Returns how many agreed.
pub(crate) fn replay<T: Tables>() -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let v = &mut vectors;
    let mut tables = [
        (Block::<512>::read(v)?, Block::<BYTES>::read(v)?),
        (Block::read(v)?, Block::read(v)?),
    ];
    let mut mbrs = [Block::<512>::read(v)?, Block::read(v)?];
    let mut agreed: usize = 0;
    loop {
        let question: u64 = v.next()?;
        if question == 0 {
            break;
        }
        let which: usize = v.next()?;
        let same = if question == 1 {
            let (block, entries) = tables.get_mut(which).ok_or(Failure::Malformed)?;
            block.changed(v, |block, v| {
                entries.changed(v, |entries, v| gpt::<T>(block, entries, v))
            })
        } else {
            let block = mbrs.get_mut(which).ok_or(Failure::Malformed)?;
            block.changed(v, |block, v| {
                let (blocks, room) = (v.next()?, v.next::<u64>()?);
                let answer = match room {
                    8 => T::mbr::<{ words(8) }>(block, blocks),
                    6 => T::mbr::<{ words(6) }>(block, blocks),
                    3 => T::mbr::<{ words(3) }>(block, blocks),
                    0 => T::mbr::<{ words(0) }>(block, blocks),
                    _ => return Err(Failure::Malformed),
                };
                lists(answer, v)
            })
        };
        if !same? {
            return Err(Failure::Differs(agreed));
        }
        agreed = agreed.saturating_add(1);
    }
    if agreed < FEWEST || vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}

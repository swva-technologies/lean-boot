// SPDX-License-Identifier: MIT
//! The partitions of a disk.
//!
//! What a table says is decided by the proved core behind [`lean_boot_partition`]. Here the blocks
//! are read that it needs, in the order of its specification.

use lean_boot_partition::{Header, Partition, Refusal, Table, WORDS, header_size, mbr};

use crate::volumes::Blocks;

/// The most bytes of a block.
const BLOCK: usize = 4096;
/// The memory that [`find`] needs: a block, and the entries of a table.
pub const ROOM: usize = BLOCK.saturating_add(lean_boot_partition::MOST_BYTES);

/// The table that was used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    /// The first GUID partition table.
    Primary,
    /// The table of an MBR.
    Mbr,
    /// The second GUID partition table, at the end of the disk.
    Backup,
}

/// Finds the partitions of a disk, and gives each to `each`. `None` if there is no table, or one
/// that is refused.
///
/// A block that cannot be read is like one that is damaged.
pub fn find(
    disk: &mut impl Blocks,
    words: &mut [u64; WORDS],
    room: &mut [u8],
    mut each: impl FnMut(Source, Partition),
) -> Option<Source> {
    let last = disk.blocks().checked_sub(1)?;
    for source in [Source::Primary, Source::Mbr, Source::Backup] {
        let table = match source {
            Source::Primary => gpt(disk, 1, words, room),
            Source::Mbr => first(disk, words, room),
            Source::Backup => gpt(disk, last, words, room),
        };
        match table {
            Ok(table) => {
                table.partitions().for_each(|part| each(source, part));
                return Some(source);
            }
            Err(Refusal::Refused) => return None,
            Err(Refusal::Invalid) => {}
        }
    }
    None
}

/// Reads some blocks into the first bytes of the room.
fn read<'r>(
    disk: &mut impl Blocks,
    first: u64,
    length: usize,
    room: &'r mut [u8],
) -> Result<&'r [u8], Refusal> {
    let whole = length.checked_next_multiple_of(disk.block_size() as usize);
    let place = whole.and_then(|whole| room.get_mut(..whole));
    let place = place.ok_or(Refusal::Refused)?;
    disk.read(first, place).map_err(|_| Refusal::Invalid)?;
    place.get(..length).ok_or(Refusal::Refused)
}

/// Reads the GUID partition table with its header in this block.
fn gpt<'w>(
    disk: &mut impl Blocks,
    at: u64,
    words: &'w mut [u64; WORDS],
    room: &mut [u8],
) -> Result<Table<'w>, Refusal> {
    let block = read(disk, at, disk.block_size() as usize, room)?;
    // The checksum counts its own four bytes as zeros.
    let size = header_size(block).ok_or(Refusal::Invalid)?;
    let (start, rest) = (block.get(..16), block.get(20..size));
    let (start, rest) = (start.unwrap_or_default(), rest.unwrap_or_default());
    let sum = lean_boot_crc32::of_all(&[start, &[0; 4], rest]);
    let header = Header::read(block, disk.blocks(), at, sum, words)?;
    let length = usize::try_from(header.bytes()).map_err(|_| Refusal::Refused)?;
    let entries = read(disk, header.first(), length, room)?;
    header.entries(entries, lean_boot_crc32::of(entries))
}

/// Reads the table of an MBR, in the first block.
fn first<'w>(
    disk: &mut impl Blocks,
    words: &'w mut [u64; WORDS],
    room: &mut [u8],
) -> Result<Table<'w>, Refusal> {
    let block = read(disk, 0, disk.block_size() as usize, room)?;
    mbr(block, disk.blocks(), words)
}

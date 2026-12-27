// SPDX-License-Identifier: MIT
//! Replays the vectors that `HashVectors.lean` prints: messages of each length up to four blocks, and
//! the specification's hashes. Each message is also hashed in pieces.

use crate::replay::{Failure, Numbers};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/hashes.vectors"));
/// How many messages there are, one of each length.
const MESSAGES: usize = 257;
/// The number that ends the vectors.
const END: usize = 999;
/// The longest message that is cut at each place. It has two blocks and a little more.
const CUT: usize = 130;

/// A hash of some pieces to replay.
pub(crate) type Hash = fn(&[&[u8]]) -> [u8; 32];

/// Compares a hash's answers with the specification's. Returns how many agreed.
pub(crate) fn replay(hash: Hash) -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let mut memory = [0; MESSAGES];
    let mut agreed: usize = 0;
    for length in 0..MESSAGES {
        if vectors.next::<usize>()? != length {
            return Err(Failure::Malformed);
        }
        let message = memory.get_mut(..length).ok_or(Failure::Malformed)?;
        for byte in message.iter_mut() {
            *byte = vectors.next()?;
        }
        let mut expected = [0; 32];
        for byte in &mut expected {
            *byte = vectors.next()?;
        }
        let mut same = |pieces: &[&[u8]]| {
            if hash(pieces) != expected {
                return Err(Failure::Differs(agreed));
            }
            agreed = agreed.saturating_add(1);
            Ok(())
        };
        let message = &*message;
        same(&[message])?;
        let last = if length <= CUT { length } else { 0 };
        for cut in 0..last {
            let (first, second) = message.split_at_checked(cut).ok_or(Failure::Malformed)?;
            same(&[first, second])?;
            let (middle, end) = second.split_at_checked(1).ok_or(Failure::Malformed)?;
            same(&[first, middle, &[], end])?;
        }
    }
    if vectors.next::<usize>()? != END || vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}

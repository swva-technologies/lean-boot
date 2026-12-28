// SPDX-License-Identifier: MIT
//! Replays the vectors that `DeviceVectors.lean` prints: questions about what devices and
//! terminals say, each with the specification's answer.

use lean_boot_device::calls;

use crate::replay::{Failure, Numbers};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/devices.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 12_000;

/// Answers a question: its number, and four numbers of which it uses some.
pub(crate) type Answer = fn(u64, [u64; 4]) -> Option<u64>;

/// The linked calls.
pub(crate) fn linked(question: u64, [a, b, c, d]: [u64; 4]) -> Option<u64> {
    Some(match question {
        1 => calls::kind(a, b, c),
        2 => calls::features(a, b),
        3 => calls::block_size(a, b),
        4 => calls::blocks(a, b),
        5 => calls::largest(a, b, c, d),
        6 => calls::refusal(a, b, c, d),
        7 => calls::sector(a, b, c),
        8 => calls::piece(a, b),
        9 => calls::whole(a, b, c),
        10 => calls::inside(a, b, c, d),
        11 => calls::page_from(a),
        12 => calls::beside(a, b, c, d),
        13 => calls::key(a, b),
        14 => calls::quiet(a),
        15 => calls::framed(a, b),
        _ => return None,
    })
}

/// Compares the answers with the specification's. Returns how many agreed.
pub(crate) fn replay(answer: Answer) -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let mut agreed: usize = 0;
    loop {
        let question = vectors.next()?;
        if question == 0 {
            break;
        }
        let mut numbers = [0; 4];
        for number in &mut numbers {
            *number = vectors.next()?;
        }
        let expected = vectors.next()?;
        if answer(question, numbers).ok_or(Failure::Malformed)? != expected {
            return Err(Failure::Differs(agreed));
        }
        agreed = agreed.saturating_add(1);
    }
    if agreed < FEWEST || vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}

// SPDX-License-Identifier: MIT
//! The decisions on what devices and terminals say, written directly in Rust. They exist only
//! to be compared with the proved ones, in answers and in instructions; nothing else may use
//! them.

/// The bytes of a page.
const PAGE: u64 = 4096;

/// Answers a question, as [`crate::devices::linked`] does.
pub(crate) fn written(question: u64, [a, b, c, d]: [u64; 4]) -> Option<u64> {
    Some(match question {
        1 => match (a, b, c) {
            (2..=4, 0x7472_6976, 2) => a,
            _ => 0,
        },
        2 if b >> 32 & 1 == 0 => 0,
        2 => b & (3 << 32 | if a == 2 { 0x262 } else { 0 }),
        3 => match b {
            _ if a >> 6 & 1 == 0 => 512,
            512 | 4096 => b,
            _ => 0,
        },
        4 if b >= 1 << 55 => 0,
        4 => a
            .checked_div(512)
            .and_then(|n| quotient(a, b, n))
            .unwrap_or(0),
        5 => {
            let room = if b >> 1 & 1 == 1 { c.min(d) } else { c };
            room.saturating_sub(room.checked_rem(a).unwrap_or(room))
        }
        6 => match (d.checked_rem(b), d.checked_div(b)) {
            (Some(0), Some(count)) if b_fits(a, c, count) => 0,
            (Some(0), _) => 2,
            _ => 1,
        },
        7 => b.wrapping_mul(a / 512).wrapping_add(c / 512),
        8 => a.min(b),
        9 => u64::from(a == b && c == 0),
        10 => u64::from(end(a, b) <= end(c, d) && c <= a),
        11 => page_from(a.into()),
        12 if end(a, b) <= c.into() || end(c, d) <= a.into() => a,
        12 => page_from(end(c, d)),
        13 => key(a, b),
        14 if a == 1 => 0x17 << 32,
        14 => 0,
        15 => u64::from(a.is_multiple_of(0x1_0000) && b.is_multiple_of(0x1_0000) && b >= 0x2_0000),
        _ => return None,
    })
}

/// How many blocks of `size` bytes so many sectors are. A block of no whole sector has as many
/// as C's quotient of the two on Arm, 0.
fn quotient(size: u64, sectors: u64, each: u64) -> Option<u64> {
    if size == 0 {
        None
    } else {
        sectors.checked_div(each)
    }
}

/// Whether so many blocks from the first on are on the disk.
fn b_fits(blocks: u64, first: u64, count: u64) -> bool {
    first.checked_add(count).is_some_and(|end| end <= blocks)
}

/// The end of a range.
fn end(start: u64, length: u64) -> u128 {
    u128::from(start).saturating_add(length.into())
}

/// The first page from an address on.
fn page_from(at: u128) -> u64 {
    let page = at.next_multiple_of(PAGE.into());
    u64::try_from(page).unwrap_or(0)
}

/// Takes one byte of a key.
fn key(state: u64, byte: u64) -> u64 {
    let digit = byte.wrapping_sub(48);
    let inner = matches!(byte, 32..=63);
    match state {
        1 => match byte {
            91 => 2,
            79 => 3,
            27 => 0x17 << 32 | 1,
            _ => plain(byte),
        },
        2 if digit < 10 => digit.wrapping_add(16),
        2 if inner => 128,
        2 | 3 => last(byte, letter(byte)),
        16..=115 if digit < 10 => {
            let n = state.wrapping_sub(16).wrapping_mul(10).wrapping_add(digit);
            n.min(99).wrapping_add(16)
        }
        16..=115 if inner => state.wrapping_add(112),
        128..=227 if inner => state,
        16..=115 | 128..=227 => {
            let n = state.wrapping_sub(if state < 128 { 16 } else { 128 });
            last(byte, if byte == 126 { number(n) } else { letter(byte) })
        }
        _ => plain(byte),
    }
}

fn plain(byte: u64) -> u64 {
    match byte {
        27 => 1,
        127 => 8 << 16,
        0..=126 => byte << 16,
        _ => 0,
    }
}

fn last(byte: u64, scan: u64) -> u64 {
    if matches!(byte, 32..=126) {
        scan << 32
    } else {
        plain(byte)
    }
}

const fn letter(byte: u64) -> u64 {
    match byte {
        65 => 1,
        66 => 2,
        67 => 3,
        68 => 4,
        72 => 5,
        70 => 6,
        80 => 11,
        81 => 12,
        82 => 13,
        83 => 14,
        _ => 0,
    }
}

const fn number(n: u64) -> u64 {
    match n {
        1 | 7 => 5,
        2 => 7,
        3 => 8,
        4 | 8 => 6,
        5 => 9,
        6 => 10,
        11 => 11,
        12 => 12,
        13 => 13,
        14 => 14,
        15 => 15,
        17 => 16,
        18 => 17,
        19 => 18,
        20 => 19,
        21 => 20,
        23 => 21,
        24 => 22,
        _ => 0,
    }
}

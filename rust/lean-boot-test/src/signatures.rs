// SPDX-License-Identifier: MIT
//! Replays the vectors that `SignatureVectors.lean` prints: a signature with changes, and the
//! specification's answers.

use crate::replay::{Failure, Numbers};

/// A key, a signature and what it signs, from `signed_file.py`.
const SIGNED: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/signed.bin"));
/// The changes and the answers, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/signatures.vectors"));
/// The number that ends the vectors.
const END: usize = 99999;

/// What checks a signature, to replay.
pub(crate) type Signed = for<'a> fn(&[u8; 32], &'a [u8]) -> Option<&'a [u8]>;

/// Compares the answers with the specification's. Returns how many agreed.
pub(crate) fn replay(signed: Signed) -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let mut agreed: usize = 0;
    loop {
        let at: usize = vectors.next()?;
        if at == END {
            break;
        }
        let mut file = [0; SIGNED.len()];
        file.copy_from_slice(SIGNED);
        let change: u8 = vectors.next()?;
        *file.get_mut(at).ok_or(Failure::Malformed)? ^= change;
        let file = file.get(..vectors.next()?).ok_or(Failure::Malformed)?;
        let (key, bytes) = file.split_first_chunk().ok_or(Failure::Malformed)?;
        let expected = match vectors.next()? {
            0_u8 => None,
            1 => bytes.get(lean_boot_signature::SIGNATURE..),
            _ => return Err(Failure::Malformed),
        };
        if signed(key, bytes) != expected {
            return Err(Failure::Differs(agreed));
        }
        agreed = agreed.saturating_add(1);
    }
    if vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}

/// The key, and the signature with what it signs.
#[cfg(target_os = "none")]
pub(crate) fn right() -> Option<(&'static [u8; 32], &'static [u8])> {
    SIGNED.split_first_chunk()
}

/// Checks the cases of a file that `scripts/signature_vectors.py` wrote. Each has a key, the size of what follows
/// in four bytes, a signature with its message, and a byte that is 1 if the signature is right.
#[cfg(not(target_os = "none"))]
pub(crate) fn check(signed: Signed, mut cases: &[u8]) -> Result<usize, Failure> {
    let mut agreed: usize = 0;
    while !cases.is_empty() {
        let (key, rest) = cases.split_first_chunk().ok_or(Failure::Malformed)?;
        let (size, rest) = rest.split_first_chunk().ok_or(Failure::Malformed)?;
        let size = usize::try_from(u32::from_le_bytes(*size)).or(Err(Failure::Malformed))?;
        let (bytes, rest) = rest.split_at_checked(size).ok_or(Failure::Malformed)?;
        let (right, rest) = rest.split_first().ok_or(Failure::Malformed)?;
        if signed(key, bytes).is_some() != (*right == 1) {
            return Err(Failure::Differs(agreed));
        }
        agreed = agreed.saturating_add(1);
        cases = rest;
    }
    Ok(agreed)
}

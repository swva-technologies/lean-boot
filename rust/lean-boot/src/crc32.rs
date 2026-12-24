// SPDX-License-Identifier: MIT
//! The CRC-32 of UEFI's tables and of `CalculateCrc32`.

/// The polynomial, with its bits the other way round.
const POLYNOMIAL: u32 = 0xedb8_8320;

/// What four more bits do to the sum, by the low four bits of the sum.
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
                sum >> 1 ^ POLYNOMIAL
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

/// The CRC-32 of some bytes.
#[must_use]
pub fn of(bytes: &[u8]) -> u32 {
    // Four bits are always the number of a step.
    let four = |sum: u32| sum >> 4 ^ STEPS.get((sum & 15) as usize).copied().unwrap_or(0);
    !bytes
        .iter()
        .fold(!0, |sum, &byte| four(four(sum ^ u32::from(byte))))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_sums() {
        // The check value that the catalogue of CRC algorithms gives for this one.
        assert_eq!(of(b"123456789"), 0xcbf4_3926);
        assert_eq!(of(b""), 0);
    }
}

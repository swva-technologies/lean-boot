// SPDX-License-Identifier: MIT
//! The order of letters, as `EFI_UNICODE_COLLATION_PROTOCOL` has it for English, and names of
//! FAT. Letters are those of Latin-1.

/// The capital of a letter.
#[must_use]
pub const fn upper(unit: u16) -> u16 {
    match unit {
        0x61..=0x7a | 0xe0..=0xf6 | 0xf8..=0xfe => unit.wrapping_sub(0x20),
        _ => unit,
    }
}

/// The small letter of a letter.
#[must_use]
pub const fn lower(unit: u16) -> u16 {
    match unit {
        0x41..=0x5a | 0xc0..=0xd6 | 0xd8..=0xde => unit.wrapping_add(0x20),
        _ => unit,
    }
}

/// How two strings compare if capitals and small letters are the same: less than 0, 0, or more.
#[must_use]
pub fn compare(first: &[u16], second: &[u16]) -> i64 {
    let ended = |text: &[u16], i: usize| upper(text.get(i).copied().unwrap_or(0));
    for i in 0..=first.len().max(second.len()) {
        let (a, b) = (ended(first, i), ended(second, i));
        if a != b {
            return i64::from(a).saturating_sub(b.into());
        }
    }
    0
}

/// Whether a set of characters, up to its closing bracket, has this one. Gives what follows the
/// bracket too. `None` if there is no bracket, or a range has no end.
fn set(mut pattern: &[u16], unit: u16) -> Option<(bool, &[u16])> {
    const CLOSE: u16 = b']' as u16;
    const TO: u16 = b'-' as u16;
    let unit = upper(unit);
    let mut found = false;
    let mut before = 0;
    loop {
        match *pattern {
            [CLOSE, ref rest @ ..] => return Some((found, rest)),
            [TO, CLOSE, ..] | [] | [TO] => return None,
            [TO, end, ref rest @ ..] => {
                found |= (upper(before)..=upper(end)).contains(&unit);
                (before, pattern) = (end, rest);
            }
            [one, ref rest @ ..] => {
                found |= upper(one) == unit;
                (before, pattern) = (one, rest);
            }
        }
    }
}

/// Whether a string is of the form of a pattern: `*` is any string, `?` any character, and `[`
/// begins a set of characters.
///
/// The work is at most the product of the two lengths: only the last `*` has to be tried again.
#[must_use]
pub fn matches(mut text: &[u16], mut pattern: &[u16]) -> bool {
    const ANY: u16 = b'*' as u16;
    const ONE: u16 = b'?' as u16;
    const SET: u16 = b'[' as u16;
    let mut again: Option<(&[u16], &[u16])> = None;
    loop {
        let step = match (pattern, text) {
            ([ANY, rest @ ..], _) => {
                (again, pattern) = (Some((text, rest)), rest);
                continue;
            }
            ([], []) => return true,
            ([], _) | (_, []) => None,
            ([ONE, rest @ ..], [_, after @ ..]) => Some((after, rest)),
            ([SET, rest @ ..], [unit, after @ ..]) => match set(rest, *unit) {
                Some((true, rest)) => Some((after, rest)),
                Some((false, _)) => None,
                None => return false,
            },
            ([wanted, rest @ ..], [unit, after @ ..]) => {
                (upper(*wanted) == upper(*unit)).then_some((after, rest))
            }
        };
        (text, pattern) = if let Some(step) = step {
            step
        } else {
            // The string that the last `*` stands for gets one character longer.
            let Some(([_, longer @ ..], rest)) = again else {
                return false;
            };
            again = Some((longer, rest));
            (longer, rest)
        };
    }
}

/// The character for a name of FAT, or `None` if it may not be in one. The spaces and dots that
/// are left out of such names are for the caller.
#[must_use]
pub fn to_fat(unit: u16) -> Option<u8> {
    let byte = u8::try_from(upper(unit)).ok().filter(u8::is_ascii)?;
    let good = byte.is_ascii_alphanumeric() || b"$%'-_@~`!(){}^#&".contains(&byte);
    good.then_some(byte)
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use std::vec::Vec;

    fn units(text: &str) -> Vec<u16> {
        text.encode_utf16().collect()
    }

    #[test]
    fn letters_have_an_order() {
        let compare = |a, b| compare(&units(a), &units(b)).signum();
        assert_eq!(compare("grub.CFG", "GRUB.cfg"), 0);
        assert_eq!(compare("", ""), 0);
        assert_eq!(compare("ab", "abc"), -1);
        assert_eq!(compare("b", "ABC"), 1);
        assert_eq!(compare("\u{e9}", "\u{c9}"), 0);
        // The signs for times and division are no letters.
        assert_eq!(compare("\u{f7}", "\u{d7}"), 1);
        for unit in 0..=u16::MAX {
            assert_eq!(upper(lower(unit)), upper(unit));
            assert_eq!(lower(upper(unit)), lower(unit));
        }
    }

    #[test]
    fn patterns_match() {
        let matches = |text, pattern| matches(&units(text), &units(pattern));
        for (text, pattern) in [
            ("", ""),
            ("", "*"),
            ("shim.efi", "*.EFI"),
            ("a.b.c", "*.c"),
            ("abcabd", "*ab?"),
            ("abc", "a**c"),
            ("x7", "x[0-9]"),
            ("xB", "x[a-c]"),
            ("x-", "x[,-.]"),
            ("ab", "[abc][abc]"),
        ] {
            assert!(matches(text, pattern), "{text} {pattern}");
        }
        for (text, pattern) in [
            ("a", ""),
            ("", "?"),
            ("ab", "a"),
            ("abc", "*b"),
            ("x7", "x[a-z]"),
            ("a", "[a"),
            ("a", "[a-]"),
            ("a", "[]"),
        ] {
            assert!(!matches(text, pattern), "{text} {pattern}");
        }
        // This would take for ever if every `*` were tried again.
        let (text, pattern) = ("a".repeat(1000), "*a".repeat(400) + "b");
        assert!(!matches(&text, &pattern));
    }

    #[test]
    fn names_of_fat_have_few_characters() {
        assert_eq!(to_fat(u16::from(b'a')), Some(b'A'));
        assert_eq!(to_fat(u16::from(b'~')), Some(b'~'));
        for unit in [0x20, 0x2b, 0x2e, 0x2f, 0x7f, 0xe9, 0x141, 0x2713, 0] {
            assert_eq!(to_fat(unit), None);
        }
    }
}

// SPDX-License-Identifier: MIT
//! Text for a terminal: UEFI's characters, colors and cursor as UTF-8 and the control sequences
//! of ECMA-48.

use core::fmt::{self, Write};

/// The size of the screen. A terminal does not say how large it is, and this is the size that
/// every program must be able to use.
pub const COLUMNS: u32 = 80;
/// Its lines.
pub const ROWS: u32 = 25;
/// Light gray on black.
pub const USUAL: u8 = 7;

/// Bytes to send, up to 512.
#[derive(Debug)]
pub struct Line {
    bytes: [u8; 512],
    length: usize,
}

impl Default for Line {
    fn default() -> Self {
        Self {
            bytes: [0; 512],
            length: 0,
        }
    }
}

impl Line {
    /// What it holds.
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        self.bytes.get(..self.length).unwrap_or_default()
    }
}

impl Write for Line {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let end = self.length.saturating_add(text.len());
        let place = self.bytes.get_mut(self.length..end).ok_or(fmt::Error)?;
        place.copy_from_slice(text.as_bytes());
        self.length = end;
        Ok(())
    }
}

/// What a program sees of the screen.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Screen {
    /// The colors: four bits for the text, and three for what is behind it.
    pub attribute: u8,
    /// Where the cursor is.
    pub column: u32,
    /// Its line.
    pub row: u32,
    /// Whether it is shown.
    pub cursor: bool,
}

impl Default for Screen {
    fn default() -> Self {
        Self {
            attribute: USUAL,
            column: 0,
            row: 0,
            cursor: true,
        }
    }
}

/// Whether a character can be shown or moves the cursor.
#[must_use]
pub const fn is_known(unit: u16) -> bool {
    matches!(unit, 8 | 10 | 13 | 0x20..=0x7e | 0xa0..=0xd7ff | 0xe000..=0xfffd)
}

impl Screen {
    /// Writes one character of UCS-2. One that is not known becomes a question mark, and the
    /// answer is `false`.
    pub fn put(&mut self, unit: u16, out: &mut Line) -> bool {
        let known = is_known(unit);
        let text = if known {
            char::from_u32(unit.into()).unwrap_or('?')
        } else {
            '?'
        };
        let _ = out.write_char(text);
        let last = ROWS.saturating_sub(1);
        match text {
            '\u{8}' => self.column = self.column.saturating_sub(1),
            '\r' => self.column = 0,
            '\n' => self.row = last.min(self.row.saturating_add(1)),
            _ => {
                self.column = self.column.saturating_add(1);
                if self.column == COLUMNS {
                    self.column = 0;
                    self.row = last.min(self.row.saturating_add(1));
                    // A terminal goes to the next line only when it gets one more character.
                    let _ = out.write_str("\r\n");
                }
            }
        }
        known
    }

    /// Sets the colors. `false` if there are none of this number.
    pub fn color(&mut self, attribute: u64, out: &mut Line) -> bool {
        let Some(new) = u8::try_from(attribute).ok().filter(|new| *new < 0x80) else {
            return false;
        };
        if new != self.attribute {
            self.attribute = new;
            // UEFI's blue is 1 and its red 4, and a terminal's are the other way round.
            let swapped = |color: u8| color & 2 | color >> 2 & 1 | (color & 1) << 2;
            let bright = if new & 8 == 0 { "" } else { "1;" };
            let (text, behind) = (swapped(new & 7), swapped(new >> 4));
            let _ = write!(out, "\x1b[0;{bright}3{text};4{behind}m");
        }
        true
    }

    /// Clears the screen, and puts the cursor at its start.
    pub fn clear(&mut self, out: &mut Line) {
        (self.column, self.row) = (0, 0);
        let _ = out.write_str("\x1b[2J\x1b[H");
    }

    /// Puts the cursor somewhere. `false` if that is not on the screen.
    pub fn go(&mut self, column: u64, row: u64, out: &mut Line) -> bool {
        let on = |at: u64, size: u32| u32::try_from(at).ok().filter(|at| *at < size);
        let (Some(column), Some(row)) = (on(column, COLUMNS), on(row, ROWS)) else {
            return false;
        };
        (self.column, self.row) = (column, row);
        let (line, place) = (row.saturating_add(1), column.saturating_add(1));
        let _ = write!(out, "\x1b[{line};{place}H");
        true
    }

    /// Shows the cursor or hides it.
    pub fn show(&mut self, cursor: bool, out: &mut Line) {
        self.cursor = cursor;
        let _ = out.write_str(if cursor { "\x1b[?25h" } else { "\x1b[?25l" });
    }

    /// Sets everything back to how it was at first.
    pub fn reset(&mut self, out: &mut Line) {
        *self = Self::default();
        let _ = out.write_str("\x1b[0;37;40m");
        self.clear(out);
        self.show(true, out);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn characters_move_the_cursor() {
        let (mut screen, mut out) = (Screen::default(), Line::default());
        for unit in "aé—\r\n\u{8}x\u{8}".encode_utf16() {
            assert!(screen.put(unit, &mut out));
        }
        assert_eq!(out.bytes(), "aé—\r\n\u{8}x\u{8}".as_bytes());
        assert_eq!((screen.column, screen.row), (0, 1));
        let mut out = Line::default();
        for unit in [0x1b, 0x7f, 0x9b, 0xd800, 0xffff] {
            assert!(!screen.put(unit, &mut out));
        }
        assert_eq!(out.bytes(), b"?????");
        let (mut full, mut out) = (Screen::default(), Line::default());
        for unit in [65; 81] {
            full.put(unit, &mut out);
        }
        assert_eq!((full.column, full.row), (1, 1));
        assert_eq!(out.bytes().get(79..), Some(&b"A\r\nA"[..]));
        for _ in 0..COLUMNS * ROWS {
            screen.put(65, &mut Line::default());
        }
        assert_eq!((screen.column, screen.row), (5, 24));
    }

    #[test]
    fn colors_and_places_are_control_sequences() {
        let (mut screen, mut out) = (Screen::default(), Line::default());
        assert!(screen.color(0x1c, &mut out) && screen.color(0x1c, &mut out));
        assert!(!screen.color(0x80, &mut out) && !screen.color(u64::MAX, &mut out));
        assert!(screen.go(79, 24, &mut out) && !screen.go(80, 0, &mut out));
        assert!(!screen.go(0, 25, &mut out));
        assert_eq!(out.bytes(), b"\x1b[0;1;31;44m\x1b[25;80H");
        assert_eq!(
            (screen.column, screen.row, screen.attribute),
            (79, 24, 0x1c)
        );
        screen.reset(&mut Line::default());
        assert_eq!(screen, Screen::default());
    }
}

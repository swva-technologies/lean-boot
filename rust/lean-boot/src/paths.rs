// SPDX-License-Identifier: MIT
//! Device paths as bytes, and as text (UEFI 2.11, chapter 10).

use core::fmt::{self, Write};

use lean_boot_uefi::Guid;

/// The type of the nodes that end something.
pub const END: u8 = 0x7f;
/// The node that ends a whole path.
pub const END_WHOLE: [u8; 4] = [END, 0xff, 4, 0];
/// The node that ends one of several paths in a row.
pub const END_ONE: [u8; 4] = [END, 1, 4, 0];

/// A node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Node<'p> {
    /// Its type.
    pub kind: u8,
    /// Its subtype.
    pub sub: u8,
    /// The bytes after the header.
    pub data: &'p [u8],
}

impl Node<'_> {
    /// Whether it ends a path or one of several.
    #[must_use]
    pub const fn is_end(&self) -> bool {
        self.kind == END
    }
}

/// The first node of some bytes, and what comes after it.
#[must_use]
pub fn split(path: &[u8]) -> Option<(Node<'_>, &[u8])> {
    let (&[kind, sub, low, high], _) = path.split_first_chunk()?;
    let (node, rest) = path.split_at_checked(u16::from_le_bytes([low, high]).into())?;
    let data = node.get(4..)?;
    Some((Node { kind, sub, data }, rest))
}

/// The nodes of a path up to its end, which is included.
pub fn nodes(mut path: &[u8]) -> impl Iterator<Item = Node<'_>> {
    core::iter::from_fn(move || {
        let (node, rest) = split(path)?;
        path = if (node.kind, node.sub) == (END, 0xff) {
            &[]
        } else {
            rest
        };
        Some(node)
    })
}

/// A little-endian number at the start of some bytes, or 0 if they are too few.
fn number<const N: usize>(data: &[u8], at: usize) -> u64 {
    let bytes = data.get(at..).and_then(<[u8]>::first_chunk::<N>);
    let bytes = bytes.map_or(&[][..], |bytes| bytes);
    let bytes = bytes.iter().rev();
    bytes.fold(0, |sum, &byte| sum << 8 | u64::from(byte))
}

/// Writes a GUID as everybody does.
fn guid(guid: Guid, out: &mut impl Write) -> fmt::Result {
    let data = guid.0;
    let (a, b, c) = (
        number::<4>(&data, 0),
        number::<2>(&data, 4),
        number::<2>(&data, 6),
    );
    write!(out, "{a:08X}-{b:04X}-{c:04X}-")?;
    for (i, byte) in data.iter().enumerate().skip(8) {
        write!(out, "{}{byte:02X}", if i == 10 { "-" } else { "" })?;
    }
    Ok(())
}

/// Writes bytes in hexadecimal.
fn hexadecimal(data: &[u8], out: &mut impl Write) -> fmt::Result {
    data.iter().try_for_each(|byte| write!(out, "{byte:02X}"))
}

/// Writes a vendor's node: its GUID, and what else it holds.
fn vendor(name: &str, data: &[u8], out: &mut impl Write) -> fmt::Result {
    let Some((id, rest)) = data.split_first_chunk() else {
        return write!(out, "{name}()");
    };
    write!(out, "{name}(")?;
    guid(Guid(*id), out)?;
    if !rest.is_empty() {
        out.write_char(',')?;
        hexadecimal(rest, out)?;
    }
    out.write_char(')')
}

/// Writes a node as UEFI's section 10.6.1.6 says. The sorts of nodes that a guest of Odo can
/// have, and those that programs make for files, have names. The others are written as numbers,
/// in the form that is there for them.
///
/// # Errors
///
/// Those of `out`.
pub fn describe(node: &Node<'_>, out: &mut impl Write) -> fmt::Result {
    let data = node.data;
    match (node.kind, node.sub, data.len()) {
        (1, 3, 20) => write!(
            out,
            "MemoryMapped({:#x},{:#x},{:#x})",
            number::<4>(data, 0),
            number::<8>(data, 4),
            number::<8>(data, 12)
        ),
        (1, 4, 16..) => vendor("VenHw", data, out),
        (3, 10, 16..) => vendor("VenMsg", data, out),
        (4, 3, 16..) => vendor("VenMedia", data, out),
        (4, 1, 38) => {
            write!(out, "HD({},", number::<4>(data, 0))?;
            match (data.get(37), data.get(20..).and_then(<[u8]>::first_chunk)) {
                (Some(1), _) => write!(out, "MBR,{:#010x}", number::<4>(data, 20))?,
                (Some(2), Some(id)) => {
                    out.write_str("GPT,")?;
                    guid(Guid(*id), out)?;
                }
                (sort, _) => write!(out, "{},0", sort.copied().unwrap_or(0))?,
            }
            let (start, size) = (number::<8>(data, 4), number::<8>(data, 12));
            write!(out, ",{start:#x},{size:#x})")
        }
        (4, 4, _) => {
            let (units, _) = data.as_chunks::<2>();
            let units = units.iter().map(|unit| u16::from_le_bytes(*unit));
            char::decode_utf16(units.take_while(|unit| *unit != 0))
                .try_for_each(|c| out.write_char(c.unwrap_or(char::REPLACEMENT_CHARACTER)))
        }
        (kind, sub, _) => {
            match kind {
                1 => write!(out, "HardwarePath({sub}")?,
                2 => write!(out, "AcpiPath({sub}")?,
                3 => write!(out, "Msg({sub}")?,
                4 => write!(out, "MediaPath({sub}")?,
                5 => write!(out, "BbsPath({sub}")?,
                _ => write!(out, "Path({kind},{sub}")?,
            }
            if !data.is_empty() {
                out.write_char(',')?;
                hexadecimal(data, out)?;
            }
            out.write_char(')')
        }
    }
}

/// Writes a path, or several in a row.
///
/// # Errors
///
/// Those of `out`.
pub fn describe_all(path: &[u8], out: &mut impl Write) -> fmt::Result {
    let mut between = "";
    let mut several = false;
    for node in nodes(path) {
        if node.is_end() {
            // A comma goes before the next one, if there is one.
            (between, several) = ("", true);
            continue;
        }
        out.write_str(if core::mem::take(&mut several) {
            ","
        } else {
            between
        })?;
        describe(&node, out)?;
        between = "/";
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use std::string::String;
    use std::vec::Vec;

    fn node(kind: u8, sub: u8, data: &[u8]) -> Vec<u8> {
        let [low, high] = u16::try_from(data.len().saturating_add(4))
            .unwrap_or(0)
            .to_le_bytes();
        [&[kind, sub, low, high], data].concat()
    }

    fn text(path: &[u8]) -> String {
        let mut out = String::new();
        let _ = describe_all(path, &mut out);
        out
    }

    #[test]
    fn paths_have_the_usual_text() {
        let id: Vec<u8> = (1..=16).collect();
        let name: Vec<u8> = "\\EFI\\BOOT\\BOOTAA64.EFI\0"
            .encode_utf16()
            .flat_map(u16::to_le_bytes)
            .collect();
        let numbers = [1_u64, 0x800, 0x1000].map(u64::to_le_bytes);
        let place = [&numbers[0][..4], &numbers[1], &numbers[2], &id].concat();
        let disk = node(1, 4, &[&id[..], &[0xab, 0]].concat());
        let gpt = node(4, 1, &[&place[..], &[2, 2]].concat());
        let file = node(4, 4, &name);
        let whole = [disk.clone(), gpt, file, END_WHOLE.to_vec()].concat();
        assert_eq!(
            text(&whole),
            "VenHw(04030201-0605-0807-090A-0B0C0D0E0F10,AB00)/\
             HD(1,GPT,04030201-0605-0807-090A-0B0C0D0E0F10,0x800,0x1000)/\
             \\EFI\\BOOT\\BOOTAA64.EFI"
        );
        let mbr = node(4, 1, &[&place[..], &[1, 1]].concat());
        let two = [mbr, END_ONE.to_vec(), node(3, 5, &[7]), node(9, 1, &[])].concat();
        let two = [two, END_WHOLE.to_vec(), disk].concat();
        assert_eq!(
            text(&two),
            "HD(1,MBR,0x04030201,0x800,0x1000),Msg(5,07)/Path(9,1)"
        );
        // Bytes that are no path.
        for bad in [&[][..], &[1], &[1, 4, 3, 0], &[1, 4, 9, 0, 0]] {
            assert_eq!(text(bad), "");
        }
        assert_eq!(text(&[1, 3, 4, 0, 0x7f, 0xff, 4, 0]), "HardwarePath(3)");
    }
}

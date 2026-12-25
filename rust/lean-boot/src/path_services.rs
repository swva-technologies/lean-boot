// SPDX-License-Identifier: MIT
//! The protocols that work on device paths (UEFI 2.11, sections 10.5 and 10.6).
//!
//! They answer with the address of a new block, or 0. A path that is longer than the firmware
//! accepts, or has no end, is no path.

use core::fmt::{self, Write};

use lean_boot::paths::{END_ONE, END_WHOLE, describe, describe_all, nodes, split};
use lean_boot_memory::Kind;
use lean_boot_uefi::devices::{PATH_TO_TEXT, PATH_UTILITIES, PathToText, PathUtilities};
use lean_boot_uefi::{Address, Status};

use crate::devices::publish;
use crate::pointers::Reach;
use crate::protocols::{LONGEST_PATH, install, path_bytes, protocol};
use crate::services::serve;
use crate::state::State;

/// Makes both protocols, on a handle of their own.
pub(crate) fn make(s: &mut State) -> Result<(), Status> {
    let utilities = PathUtilities {
        size,
        duplicate,
        append_path,
        append_node,
        append_instance,
        next_instance,
        is_multiple,
        create_node,
    };
    let utilities = publish(s, utilities)?;
    let handle = install(s, None, protocol(PATH_UTILITIES), utilities)?;
    let to_text = PathToText {
        node: node_to_text,
        path: path_to_text,
    };
    let to_text = publish(s, to_text)?;
    install(s, Some(handle), protocol(PATH_TO_TEXT), to_text).map(|_| ())
}

/// Bytes copied out of the memory of programs, since the answer goes there too.
pub(crate) struct Copied {
    bytes: [u8; 2 * LONGEST_PATH],
    length: usize,
}

impl Copied {
    pub(crate) const fn new() -> Self {
        Self {
            bytes: [0; _],
            length: 0,
        }
    }

    pub(crate) fn get(&self) -> &[u8] {
        self.bytes.get(..self.length).unwrap_or_default()
    }

    /// Adds bytes. `None` if there is no room.
    pub(crate) fn add(&mut self, bytes: &[u8]) -> Option<()> {
        let end = self.length.checked_add(bytes.len())?;
        let place = self.bytes.get_mut(self.length..end)?;
        place.copy_from_slice(bytes);
        self.length = end;
        Some(())
    }

    /// Adds the path at an address, with its end. An address of 0 stands for an empty path.
    fn add_path(&mut self, reach: &Reach, at: Address) -> Option<()> {
        if at == 0 {
            return self.add(&END_WHOLE);
        }
        self.add(path_bytes(reach, at).ok()?)
    }

    /// Takes the end of the whole path off again.
    fn open(&mut self) {
        self.length = self.length.saturating_sub(END_WHOLE.len());
    }

    /// Puts all of it into a new block, unless it is longer than a path may be.
    pub(crate) fn publish(&self, s: &mut State) -> Option<Address> {
        if self.length > LONGEST_PATH {
            return None;
        }
        let size = self.length as u64;
        let at = s.memory.allocate_pool(Kind::BOOT_DATA, size).ok()?;
        let place = s.reach.bytes_mut(at, size).ok()?;
        place.copy_from_slice(self.get());
        Some(at)
    }
}

/// Does the work of a function that answers with an address, or with 0.
fn answer(work: impl FnOnce(&mut State) -> Option<Address>) -> Address {
    let mut answer = 0;
    let _ = serve(|s| {
        answer = work(s).unwrap_or(0);
        Ok(())
    });
    answer
}

/// `GetDevicePathSize`.
extern "efiapi" fn size(path: Address) -> u64 {
    answer(|s| Some(path_bytes(&s.reach, path).ok()?.len() as u64))
}

/// `DuplicateDevicePath`.
extern "efiapi" fn duplicate(path: Address) -> Address {
    answer(|s| {
        let mut new = Copied::new();
        new.add(path_bytes(&s.reach, path).ok()?)?;
        new.publish(s)
    })
}

/// `AppendDevicePath`.
extern "efiapi" fn append_path(first: Address, second: Address) -> Address {
    answer(|s| {
        let mut new = Copied::new();
        new.add_path(&s.reach, first)?;
        new.open();
        new.add_path(&s.reach, second)?;
        new.publish(s)
    })
}

/// The bytes of the node at an address.
fn node_bytes(reach: &Reach, at: Address) -> Option<&[u8]> {
    let [_, _, low, high] = reach.load::<u32>(at).ok()?.to_le_bytes();
    let length = u16::from_le_bytes([low, high]);
    reach.bytes(at, length.into()).ok().filter(|b| b.len() >= 4)
}

/// `AppendDeviceNode`. Without a node, the path is copied.
extern "efiapi" fn append_node(path: Address, node: Address) -> Address {
    answer(|s| {
        let mut new = Copied::new();
        new.add_path(&s.reach, path)?;
        if node != 0 {
            new.open();
            new.add(node_bytes(&s.reach, node)?)?;
            new.add(&END_WHOLE)?;
        }
        new.publish(s)
    })
}

/// `AppendDevicePathInstance`.
extern "efiapi" fn append_instance(path: Address, instance: Address) -> Address {
    answer(|s| {
        let mut new = Copied::new();
        if path != 0 {
            new.add_path(&s.reach, path)?;
            new.open();
            new.add(&END_ONE)?;
        }
        new.add(path_bytes(&s.reach, instance).ok()?)?;
        new.publish(s)
    })
}

/// `GetNextDevicePathInstance`. The place gets the address of what follows, or 0. The one for the
/// size may be 0.
extern "efiapi" fn next_instance(place: Address, size_place: Address) -> Address {
    answer(|s| {
        let path: Address = s.reach.load(place).ok()?;
        s.reach.can_store::<Address>(place).ok()?;
        if size_place != 0 {
            s.reach.can_store::<u64>(size_place).ok()?;
        }
        let tell = |s: &mut State, size: u64| match size_place {
            0 => Ok(()),
            _ => s.reach.store(size_place, size),
        };
        if path == 0 {
            // After the last one.
            tell(s, 0).ok()?;
            return None;
        }
        let whole = path_bytes(&s.reach, path).ok()?;
        let mut new = Copied::new();
        let mut rest = whole;
        let more = loop {
            let (node, after) = split(rest)?;
            if node.is_end() {
                break after;
            }
            new.add(rest.get(..rest.len().checked_sub(after.len())?)?)?;
            rest = after;
        };
        let next = if more.is_empty() {
            0
        } else {
            let done = whole.len().checked_sub(more.len())?;
            path.checked_add(done as u64)?
        };
        new.add(&END_WHOLE)?;
        let at = new.publish(s)?;
        tell(s, new.length as u64).ok()?;
        s.reach.store(place, next).ok()?;
        Some(at)
    })
}

/// `IsDevicePathMultiInstance`.
extern "efiapi" fn is_multiple(path: Address) -> u8 {
    let found = answer(|s| {
        let mut nodes = nodes(path_bytes(&s.reach, path).ok()?);
        nodes.any(|n| n.is_end() && n.sub == 1).then_some(1)
    });
    u8::from(found == 1)
}

/// `CreateDeviceNode`. Its data is zeros.
extern "efiapi" fn create_node(kind: u8, sub: u8, length: u16) -> Address {
    answer(|s| {
        if length < 4 {
            return None;
        }
        let size = u64::from(length);
        let at = s.memory.allocate_pool(Kind::BOOT_DATA, size).ok()?;
        s.reach.bytes_mut(at, size).ok()?.fill(0);
        let [low, high] = length.to_le_bytes();
        s.reach.store(at, [kind, sub, low, high]).ok()?;
        Some(at)
    })
}

/// Text as programs have it: in UTF-16, and with a 0 at the end. Without a place, it is only
/// counted.
struct Text<'t> {
    place: &'t mut [u8],
    length: usize,
}

impl Text<'_> {
    fn unit(&mut self, unit: u16) {
        let end = self.length.saturating_add(2);
        if let Some(place) = self.place.get_mut(self.length..end) {
            place.copy_from_slice(&unit.to_le_bytes());
        }
        self.length = end;
    }
}

impl Write for Text<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        text.encode_utf16().for_each(|unit| self.unit(unit));
        Ok(())
    }
}

/// Puts text into a new block.
fn write(s: &mut State, work: impl Fn(&mut Text<'_>) -> fmt::Result) -> Option<Address> {
    let mut length = 0;
    let mut at = 0;
    for _ in 0..2 {
        let place = if length == 0 {
            &mut []
        } else {
            at = s.memory.allocate_pool(Kind::BOOT_DATA, length).ok()?;
            s.reach.bytes_mut(at, length).ok()?
        };
        let mut text = Text { place, length: 0 };
        work(&mut text).ok()?;
        text.unit(0);
        length = text.length as u64;
    }
    Some(at)
}

/// `ConvertDeviceNodeToText`. Both flags may be ignored, since the text is the longest there is.
extern "efiapi" fn node_to_text(node: Address, _display_only: u8, _shortcuts: u8) -> Address {
    answer(|s| {
        let mut copy = Copied::new();
        copy.add(node_bytes(&s.reach, node)?)?;
        let (node, _) = split(copy.get())?;
        write(s, |out| describe(&node, out))
    })
}

/// `ConvertDevicePathToText`.
extern "efiapi" fn path_to_text(path: Address, _display_only: u8, _shortcuts: u8) -> Address {
    answer(|s| {
        let mut copy = Copied::new();
        copy.add(path_bytes(&s.reach, path).ok()?)?;
        write(s, |out| describe_all(copy.get(), out))
    })
}

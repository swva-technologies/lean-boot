// SPDX-License-Identifier: MIT
//! The services on variables (UEFI 2.11, section 8.2). What the store holds and gives is for
//! the core of `lean-boot-variables` to say. Here its answers are carried between it and the
//! memory of the caller. Where UEFI leaves something open, this does what EDK II does.

use lean_boot_uefi::{Address, Guid, Status};
use lean_boot_variables::{Refusal, Store, Vendor};

use crate::Memory;

/// `EFI_VARIABLE_NON_VOLATILE`. Without a disk that keeps it, the variable is lost all the same.
const NON_VOLATILE: u32 = 1;
/// `EFI_VARIABLE_BOOTSERVICE_ACCESS`.
pub const BOOT: u32 = 2;
/// `EFI_VARIABLE_RUNTIME_ACCESS`.
pub const RUNTIME: u32 = 4;
/// Records of hardware errors, and the kinds of variables whose writer proves who it is.
const UNKNOWN: u32 = 0xb8;
/// `EFI_VARIABLE_APPEND_WRITE`.
const APPEND: u32 = 0x40;
/// The most bytes of a name. No variable in the store can have a longer one.
const LONGEST: u64 = 1 << 15;

/// `EFI_GLOBAL_VARIABLE`: whose the variables are that UEFI gives a meaning.
pub const GLOBAL: Guid = Guid::new(
    0x8be4_df61,
    0x93ca,
    0x11d2,
    [0xaa, 0x0d, 0x00, 0xe0, 0x98, 0x03, 0x2b, 0x8c],
);

/// `EFI_IMAGE_SECURITY_DATABASE`: whose the lists of Secure Boot are.
pub const SECURITY_DATABASE: Guid = Guid::new(
    0xd719_b2cb,
    0x3d3a,
    0x4596,
    [0xa3, 0xbc, 0xda, 0xd0, 0x0e, 0x67, 0x65, 0x6f],
);

/// The bytes of a name in UCS-2.
macro_rules! name {
    ($text:literal) => {{
        const TEXT: &[u8] = $text;
        const NAME: [u8; TEXT.len() * 2] = widen(TEXT);
        &NAME
    }};
}
/// A text of ASCII in UCS-2.
#[must_use]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing)]
pub const fn widen<const N: usize>(text: &[u8]) -> [u8; N] {
    let mut wide = [0; N];
    let mut i = 0;
    // This runs in the compiler alone.
    while i < text.len() && 2 * i < N {
        wide[2 * i] = text[i];
        i += 1;
    }
    wide
}

/// `BootCurrent`.
pub const BOOT_CURRENT: &[u8] = name!(b"BootCurrent");
/// `BootNext`.
pub const BOOT_NEXT: &[u8] = name!(b"BootNext");
/// `BootOrder`.
pub const BOOT_ORDER: &[u8] = name!(b"BootOrder");
/// `OsIndicationsSupported`.
pub const INDICATIONS_SUPPORTED: &[u8] = name!(b"OsIndicationsSupported");

/// `SecureBoot`: whether only programs that are allowed start.
pub const SECURE_BOOT: &[u8] = name!(b"SecureBoot");
/// `SetupMode`: whether anybody may change the keys.
pub const SETUP_MODE: &[u8] = name!(b"SetupMode");
/// `db`: what is allowed.
pub const ALLOWED: &[u8] = name!(b"db");

/// A variable that only the firmware may write.
struct Own {
    owner: Guid,
    /// Its name, and how many bytes of it count. The runtime part may hold no address, so a list of names
    /// has their bytes and does not refer to them.
    name: [u8; LONGEST_OWN],
    length: usize,
}

/// The bytes of the longest name among them.
const LONGEST_OWN: usize = INDICATIONS_SUPPORTED.len();

impl Own {
    #[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing)]
    const fn new(owner: Guid, text: &[u8]) -> Self {
        let mut name = [0; LONGEST_OWN];
        let mut i = 0;
        // This runs in the compiler alone.
        while i < text.len() {
            name[i] = text[i];
            i += 1;
        }
        let length = text.len();
        Self {
            owner,
            name,
            length,
        }
    }

    fn name(&self) -> &[u8] {
        self.name.get(..self.length).unwrap_or_default()
    }
}

/// The variables that only the firmware may write. No key of UEFI's Secure Boot is ever accepted, and
/// neither is a list, so those are among them.
static OWN: [Own; 10] = [
    Own::new(GLOBAL, BOOT_CURRENT),
    Own::new(GLOBAL, INDICATIONS_SUPPORTED),
    Own::new(GLOBAL, SECURE_BOOT),
    Own::new(GLOBAL, SETUP_MODE),
    Own::new(GLOBAL, name!(b"PK")),
    Own::new(GLOBAL, name!(b"KEK")),
    Own::new(SECURITY_DATABASE, ALLOWED),
    Own::new(SECURITY_DATABASE, name!(b"dbx")),
    Own::new(SECURITY_DATABASE, name!(b"dbt")),
    Own::new(SECURITY_DATABASE, name!(b"dbr")),
];

/// Whether only the firmware may write a variable.
fn is_own(vendor: Vendor, name: &[u8]) -> bool {
    OWN.iter()
        .any(|own| vendor == vendor_of(own.owner) && name == own.name())
}

/// Takes the variables away that only the firmware may write.
pub fn forget_own<const W: usize>(store: &mut Store<W>) {
    for own in &OWN {
        // One that is not there is no error here.
        let _ = write(store, vendor_of(own.owner), own.name(), 0, &[], false);
    }
}

/// The vendor that a GUID names.
#[must_use]
pub const fn vendor_of(guid: Guid) -> Vendor {
    let (a, b) = guid.halves();
    Vendor(a, b)
}

/// The first bytes at an address.
fn load<const N: usize>(memory: &impl Memory, at: Address) -> Result<[u8; N], Status> {
    let bytes = memory.bytes(at, N as u64)?;
    bytes
        .first_chunk()
        .copied()
        .ok_or(Status::INVALID_PARAMETER)
}

/// Puts bytes to an address, in memory that has been checked.
fn put(
    memory: &mut impl Memory,
    at: Address,
    bytes: impl Iterator<Item = u8>,
    length: u64,
) -> Result<(), Status> {
    if length != 0 {
        let to = memory.bytes_mut(at, length)?;
        for (to, byte) in to.iter_mut().zip(bytes) {
            *to = byte;
        }
    }
    Ok(())
}

fn put_number<const N: usize>(
    memory: &mut impl Memory,
    at: Address,
    bytes: [u8; N],
) -> Result<(), Status> {
    put(memory, at, bytes.into_iter(), N as u64)
}

/// How many bytes a name has before its 0. `None` if the 0 is not among the first `most` bytes.
fn name_length(memory: &impl Memory, at: Address, most: u64) -> Result<Option<u64>, Status> {
    let mut length: u64 = 0;
    loop {
        if most.saturating_sub(length) < 2 {
            return Ok(None);
        }
        if load::<2>(memory, at.saturating_add(length))? == [0, 0] {
            return Ok(Some(length));
        }
        length = length.saturating_add(2);
    }
}

/// The bytes of a name of so many, which may be none.
fn name_bytes(memory: &impl Memory, at: Address, length: u64) -> Result<&[u8], Status> {
    if length == 0 {
        Ok(&[])
    } else {
        memory.bytes(at, length)
    }
}

/// Fails if one of these addresses is 0.
fn given(addresses: &[Address]) -> Result<(), Status> {
    if addresses.contains(&0) {
        return Err(Status::INVALID_PARAMETER);
    }
    Ok(())
}

/// The addresses that `GetVariable` is given.
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct Get {
    pub name: Address,
    pub vendor: Address,
    pub attributes: Address,
    pub size: Address,
    pub data: Address,
}

/// `GetVariable`.
///
/// # Errors
///
/// The status to give.
pub fn get<const W: usize>(
    store: &mut Store<W>,
    memory: &mut impl Memory,
    ask: Get,
) -> Result<(), Status> {
    given(&[ask.name, ask.vendor, ask.size])?;
    let vendor = vendor_of(Guid(load(memory, ask.vendor)?));
    let room = u64::from_le_bytes(load(memory, ask.size)?);
    let length = name_length(memory, ask.name, LONGEST)?.ok_or(Status::NOT_FOUND)?;
    let name = name_bytes(memory, ask.name, length)?;
    let found = store.find(vendor, name).ok_or(Status::NOT_FOUND)?;
    let data = found.data();
    let length = data.len() as u64;
    // Everything is checked before the first change.
    memory.bytes_mut(ask.size, 8)?;
    if ask.attributes != 0 {
        memory.bytes_mut(ask.attributes, 4)?;
    }
    let enough = length <= room;
    if enough {
        memory.bytes_mut(ask.data, length)?;
    }
    if ask.attributes != 0 {
        let [a, b, c, d, ..] = found.attributes().to_le_bytes();
        put_number(memory, ask.attributes, [a, b, c, d])?;
    }
    put_number(memory, ask.size, length.to_le_bytes())?;
    if enough {
        put(memory, ask.data, data.iter(), length)
    } else {
        Err(Status::BUFFER_TOO_SMALL)
    }
}

/// `GetNextVariableName`.
///
/// # Errors
///
/// The status to give.
pub fn next<const W: usize>(
    store: &mut Store<W>,
    memory: &mut impl Memory,
    size: Address,
    name: Address,
    vendor: Address,
) -> Result<(), Status> {
    given(&[size, name, vendor])?;
    let room = u64::from_le_bytes(load(memory, size)?);
    let whose = vendor_of(Guid(load(memory, vendor)?));
    let length = name_length(memory, name, room.min(LONGEST))?;
    let last = name_bytes(memory, name, length.ok_or(Status::INVALID_PARAMETER)?)?;
    let found = store.next(whose, last).ok_or(Status::INVALID_PARAMETER)?;
    let found = found.ok_or(Status::NOT_FOUND)?;
    let bytes = found.name();
    let length = (bytes.len() as u64).saturating_add(2);
    memory.bytes_mut(size, 8)?;
    if room < length {
        put_number(memory, size, length.to_le_bytes())?;
        return Err(Status::BUFFER_TOO_SMALL);
    }
    memory.bytes_mut(name, length)?;
    memory.bytes_mut(vendor, 16)?;
    put_number(memory, size, length.to_le_bytes())?;
    put(memory, name, bytes.iter().chain([0, 0]), length)?;
    let Vendor(a, b) = found.vendor();
    let both = a.to_le_bytes().into_iter().chain(b.to_le_bytes());
    put(memory, vendor, both, 16)
}

/// Fails if attributes make no sense or are not supported.
fn check(attributes: u32) -> Result<(), Status> {
    if attributes & !(NON_VOLATILE | BOOT | RUNTIME | APPEND | UNKNOWN) != 0 {
        return Err(Status::INVALID_PARAMETER);
    }
    if attributes & UNKNOWN != 0 {
        return Err(Status::UNSUPPORTED);
    }
    if attributes & (RUNTIME | BOOT) == RUNTIME {
        return Err(Status::INVALID_PARAMETER);
    }
    Ok(())
}

/// What `SetVariable` is given.
#[derive(Clone, Copy, Debug)]
#[allow(missing_docs)]
pub struct Set {
    pub name: Address,
    pub vendor: Address,
    pub attributes: u32,
    pub size: u64,
    pub data: Address,
}

/// `SetVariable`.
///
/// # Errors
///
/// The status to give.
pub fn set<const W: usize>(
    store: &mut Store<W>,
    memory: &impl Memory,
    ask: Set,
) -> Result<(), Status> {
    given(&[ask.name, ask.vendor])?;
    let vendor = vendor_of(Guid(load(memory, ask.vendor)?));
    let length = name_length(memory, ask.name, LONGEST)?;
    if length == Some(0) {
        return Err(Status::INVALID_PARAMETER);
    }
    check(ask.attributes)?;
    let more = ask.attributes & APPEND != 0;
    let attributes = ask.attributes & !APPEND;
    if more && attributes & BOOT == 0 {
        return Err(Status::INVALID_PARAMETER);
    }
    let name = length.ok_or(Status::OUT_OF_RESOURCES)?;
    let name = name_bytes(memory, ask.name, name)?;
    if is_own(vendor, name) {
        return Err(Status::WRITE_PROTECTED);
    }
    let data = if ask.size == 0 {
        &[]
    } else {
        memory.bytes(ask.data, ask.size)?
    };
    write(store, vendor, name, attributes, data, more)
}

/// Writes a variable, whoever may.
///
/// # Errors
///
/// The status to give.
pub fn write<const W: usize>(
    store: &mut Store<W>,
    vendor: Vendor,
    name: &[u8],
    attributes: u32,
    data: &[u8],
    more: bool,
) -> Result<(), Status> {
    let done = store.set(vendor, name, attributes.into(), data, more);
    done.map_err(|refusal| match refusal {
        Refusal::Missing => Status::NOT_FOUND,
        Refusal::Different => Status::INVALID_PARAMETER,
        Refusal::Full => Status::OUT_OF_RESOURCES,
        Refusal::Ended => Status::WRITE_PROTECTED,
    })
}

/// `QueryVariableInfo`. The places are for how much there can be, how much is left, and how much
/// one variable can have for its name and its data.
///
/// # Errors
///
/// The status to give.
pub fn query<const W: usize>(
    store: &Store<W>,
    memory: &mut impl Memory,
    attributes: u32,
    places: [Address; 3],
    ended: bool,
) -> Result<(), Status> {
    given(&places)?;
    if attributes & (BOOT | RUNTIME) == 0 {
        return Err(Status::INVALID_PARAMETER);
    }
    check(attributes)?;
    if ended && attributes & RUNTIME == 0 {
        return Err(Status::INVALID_PARAMETER);
    }
    let space = store.space();
    let left = space.capacity.saturating_sub(space.used);
    for place in places {
        memory.bytes_mut(place, 8)?;
    }
    for (place, number) in places
        .into_iter()
        .zip([space.capacity, left, space.for_one()])
    {
        put_number(memory, place, number.to_le_bytes())?;
    }
    Ok(())
}

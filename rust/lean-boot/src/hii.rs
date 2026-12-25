// SPDX-License-Identifier: MIT
//! `EFI_HII_DATABASE_PROTOCOL` (UEFI 2.11, section 34.8): the lists of packages of programs.
//!
//! Each list is one block of pool memory, in the form in which programs give and get it. A
//! change makes a new block and puts it in the place of the old one, so one that fails changes
//! nothing. Programs can write to the blocks, so a block is read with care each time.

use lean_boot_memory::Kind as Memory;
use lean_boot_packages::{self as packages, LIST, PACKAGE, Package};
use lean_boot_uefi::hii::{self, Database, kind, news};
use lean_boot_uefi::{Address, Guid, Handle, Status, groups, protocols};

use crate::devices::publish;
use crate::pointers::Reach;
use crate::protocols::{install, path_bytes, protocol};
use crate::services::serve;
use crate::state::{State, with};
use crate::{calls, strings};

/// The most lists.
const LISTS: usize = 64;
/// The most functions that hear of changes.
const LISTENERS: usize = 32;

/// A list of packages.
#[derive(Clone, Copy)]
pub(crate) struct List {
    /// Its handle, a number that no other list ever had.
    handle: hii::List,
    /// The handle of the program that it is for.
    driver: Handle,
    /// Its block.
    pub(crate) at: Address,
    /// The bytes of the block.
    pub(crate) size: u64,
    /// Another number for each block it has had.
    version: u64,
}

/// A function that hears of changes.
#[derive(Clone, Copy)]
struct Listener {
    handle: u64,
    kind: u8,
    guid: Option<Guid>,
    news: u64,
    function: Address,
}

/// The database.
pub(crate) struct Packages {
    lists: [Option<List>; LISTS],
    listeners: [Option<Listener>; LISTENERS],
    /// The last number that was given to anything.
    last: u64,
    /// The keyboard layout in use: its GUID, and a copy of it with its size.
    layout: Option<(Guid, Address, u16)>,
}

impl Packages {
    pub(crate) const fn new() -> Self {
        Self {
            lists: [None; LISTS],
            listeners: [None; LISTENERS],
            last: 0,
            layout: None,
        }
    }

    /// A number that nothing has.
    fn number(&mut self) -> u64 {
        self.last = self.last.saturating_add(1);
        self.last
    }

    /// The list with a handle.
    pub(crate) fn list(&self, handle: hii::List) -> Result<List, Status> {
        let mut lists = self.lists.iter().flatten();
        let found = lists.find(|list| list.handle == handle);
        found.copied().ok_or(Status::NOT_FOUND)
    }

    /// The lists, the oldest first.
    pub(crate) fn all(&self) -> impl Iterator<Item = List> {
        let mut last = 0;
        core::iter::from_fn(move || {
            let newer = self.lists.iter().flatten().filter(|l| l.handle > last);
            let next = *newer.min_by_key(|list| list.handle)?;
            last = next.handle;
            Some(next)
        })
    }

    /// The lists that a program asks for: one, or all if it names none.
    fn asked(&self, handle: hii::List) -> impl Iterator<Item = List> {
        let one = move |list: &List| handle == 0 || list.handle == handle;
        self.all().filter(one)
    }
}

/// Makes the protocols, on one handle.
pub(crate) fn make(s: &mut State) -> Result<(), Status> {
    let database = Database {
        new,
        remove,
        update,
        lists,
        export,
        register,
        unregister,
        layouts,
        get_layout,
        set_layout,
        driver,
    };
    let database = publish(s, database)?;
    let handle = install(s, None, protocol(hii::DATABASE), database)?;
    strings::make(s, handle)
}

/// A number of bytes, as an address counts them.
pub(crate) const fn wide(count: usize) -> u64 {
    count as u64
}

/// Writes a list of packages. It runs twice: first it only counts.
pub(crate) struct Writer<'r> {
    /// The memory.
    pub(crate) reach: &'r mut Reach,
    to: Option<Address>,
    /// How many bytes there are so far.
    pub(crate) length: u64,
}

impl Writer<'_> {
    /// The place of the next bytes, which are counted.
    fn step(&mut self, length: u64) -> Option<Address> {
        let at = self.to.map(|to| to.saturating_add(self.length));
        self.length = self.length.saturating_add(length);
        at
    }

    /// Adds bytes.
    pub(crate) fn put(&mut self, bytes: &[u8]) -> Result<(), Status> {
        let length = wide(bytes.len());
        if let Some(at) = self.step(length) {
            self.reach.bytes_mut(at, length)?.copy_from_slice(bytes);
        }
        Ok(())
    }

    /// Adds zeros.
    pub(crate) fn zeros(&mut self, length: u64) -> Result<(), Status> {
        if let Some(at) = self.step(length) {
            self.reach.bytes_mut(at, length)?.fill(0);
        }
        Ok(())
    }

    /// Adds bytes from elsewhere in memory.
    pub(crate) fn copy(&mut self, from: Address, length: u64) -> Result<(), Status> {
        match self.step(length) {
            Some(at) => self.reach.copy(from, at, length),
            None => self.reach.bytes(from, length).map(drop),
        }
    }

    /// Adds a package with a kind and a content.
    pub(crate) fn package(
        &mut self,
        kind: u8,
        content: impl FnOnce(&mut Self) -> Result<(), Status>,
    ) -> Result<(), Status> {
        let start = self.length;
        self.zeros(wide(PACKAGE))?;
        content(self)?;
        let length = usize::try_from(self.length.saturating_sub(start)).ok();
        let header = length.and_then(|length| packages::header(kind, length));
        let header = header.ok_or(Status::OUT_OF_RESOURCES)?;
        if let Some(to) = self.to {
            self.reach.store(to.saturating_add(start), header)?;
        }
        Ok(())
    }

    /// Adds those packages of a list that are wanted.
    fn packages(
        &mut self,
        at: Address,
        size: u64,
        wanted: impl Fn(&Reach, &Package) -> bool,
    ) -> Result<(), Status> {
        let mut place = LIST;
        while let Some(found) = packages::next(self.reach.bytes(at, size)?, place) {
            place = found.range.end;
            if wanted(self.reach, &found) {
                let start = at.saturating_add(wide(found.range.start));
                self.copy(start, wide(found.range.len()))?;
            }
        }
        Ok(())
    }
}

/// Makes a block with a list. `work` adds the packages. The GUID of the list is at an address.
pub(crate) fn build(
    s: &mut State,
    guid: Address,
    work: impl Fn(&mut Writer<'_>) -> Result<(), Status>,
) -> Result<(Address, u64), Status> {
    let all = |w: &mut Writer<'_>, length: u32| {
        w.copy(guid, 16)?;
        w.put(&length.to_le_bytes())?;
        work(w)?;
        w.package(kind::END, |_| Ok(()))
    };
    let mut w = Writer {
        reach: &mut s.reach,
        to: None,
        length: 0,
    };
    all(&mut w, 0)?;
    let size = w.length;
    let length = u32::try_from(size).map_err(|_| Status::OUT_OF_RESOURCES)?;
    let at = s.memory.allocate_pool(Memory::BOOT_DATA, size)?;
    let mut w = Writer {
        reach: &mut s.reach,
        to: Some(at),
        length: 0,
    };
    let done = all(&mut w, length);
    if done.is_err() {
        let _ = s.memory.free_pool(at);
    }
    done.map(|()| (at, size))
}

/// Gives a list a new block and frees the old one.
pub(crate) fn replace(
    s: &mut State,
    handle: hii::List,
    (at, size): (Address, u64),
) -> Result<(), Status> {
    let version = s.packages.number();
    let mut lists = s.packages.lists.iter_mut().flatten();
    let list = lists.find(|list| list.handle == handle);
    let list = list.ok_or(Status::NOT_FOUND)?;
    let old = list.at;
    (list.at, list.size, list.version) = (at, size, version);
    s.memory.free_pool(old)
}

/// The next function to call: its address, and what it is told.
fn next_call(
    s: &State,
    handle: hii::List,
    version: u64,
    what: u64,
    wanted: &impl Fn(&Reach, &Package) -> bool,
    (place, slot): &mut (usize, usize),
) -> Option<(Address, Package, Address)> {
    let list = s.packages.list(handle).ok()?;
    if s.ended || list.version != version {
        return None;
    }
    loop {
        let bytes = s.reach.bytes(list.at, list.size).ok()?;
        let found = packages::next(bytes, *place)?;
        let listeners = s.packages.listeners.get(*slot..).unwrap_or_default();
        for listener in listeners {
            *slot = slot.saturating_add(1);
            if let Some(listener) = listener
                && wanted(&s.reach, &found)
                && listener.news == what
                && (listener.kind, listener.guid) == (found.kind, found.guid.map(Guid))
                && s.reach.is_code(listener.function)
            {
                let at = list.at.saturating_add(wide(found.range.start));
                return Some((listener.function, found, at));
            }
        }
        (*place, *slot) = (found.range.end, 0);
    }
}

/// Tells the functions that want to know about the packages of a list, from a place on. It must
/// not run inside [`serve`]. It ends early if one of the functions changes the list.
pub(crate) fn tell(
    handle: hii::List,
    what: u64,
    from: u64,
    wanted: impl Fn(&Reach, &Package) -> bool,
) {
    let Ok(list) = with(|s| s.packages.list(handle)) else {
        return;
    };
    let mut place = (usize::try_from(from).unwrap_or(usize::MAX), 0);
    while let Some((function, found, at)) =
        with(|s| next_call(s, handle, list.version, what, &wanted, &mut place))
    {
        let guid = found.guid.map(|_| at.saturating_add(wide(PACKAGE)));
        calls::tell_of_package(function, found.kind, guid.unwrap_or(0), at, handle, what);
    }
}

/// The length of a list that a program gives, if the list is a good one.
fn given(reach: &Reach, at: Address) -> Result<u64, Status> {
    let length = packages::length(reach.bytes(at, wide(LIST))?);
    let length = wide(length.unwrap_or(0));
    let good = packages::is_good(reach.bytes(at, length)?);
    good.then_some(length).ok_or(Status::INVALID_PARAMETER)
}

/// Whether a list in memory has a package of the same type, from a place on.
fn has_type(reach: &Reach, (at, size): (Address, u64), from: u64, of: &Package) -> bool {
    let from = usize::try_from(from).unwrap_or(usize::MAX);
    let list = reach.bytes(at, size).unwrap_or_default();
    packages::has_type(list, from, of.kind, of.guid)
}

/// `NewPackageList`. If the program's handle has a device path, the list gets it as a package.
extern "efiapi" fn new(_this: Address, from: Address, driver: Handle, place: Address) -> Status {
    let mut handle = 0;
    let done = serve(|s| {
        s.reach.can_store::<hii::List>(place)?;
        let size = given(&s.reach, from)?;
        let guid: Guid = s.reach.load(from)?;
        for list in s.packages.all().filter(|list| list.driver == driver) {
            if s.reach.load::<Guid>(list.at)? == guid {
                return Err(Status::INVALID_PARAMETER);
            }
        }
        let free = s.packages.lists.iter().position(Option::is_none);
        let free = free.ok_or(Status::OUT_OF_RESOURCES)?;
        let path = s.handles.find(driver, protocol(protocols::DEVICE_PATH));
        let path = path.ok().filter(|path| *path != 0);
        let path = path.map(|at| path_bytes(&s.reach, at).map(|path| (at, wide(path.len()))));
        let path = path.transpose()?;
        let (at, size) = build(s, from, |w| {
            w.packages(from, size, |_, found| {
                path.is_none() || found.kind != kind::DEVICE_PATH
            })?;
            match path {
                Some((at, size)) => w.package(kind::DEVICE_PATH, |w| w.copy(at, size)),
                None => Ok(()),
            }
        })?;
        handle = s.packages.number();
        if let Some(slot) = s.packages.lists.get_mut(free) {
            *slot = Some(List {
                handle,
                driver,
                at,
                size,
                version: handle,
            });
        }
        s.reach.store(place, handle)
    });
    if done == Status::SUCCESS {
        tell(handle, news::NEW, wide(LIST), |_, _| true);
    }
    done
}

/// `RemovePackageList`.
extern "efiapi" fn remove(_this: Address, handle: hii::List) -> Status {
    let known = serve(|s| s.packages.list(handle).map(drop));
    if known != Status::SUCCESS {
        return known;
    }
    tell(handle, news::REMOVE, wide(LIST), |_, _| true);
    serve(|s| {
        let list = s.packages.list(handle)?;
        for slot in &mut s.packages.lists {
            if slot.is_some_and(|slot| slot.handle == handle) {
                *slot = None;
            }
        }
        s.memory.free_pool(list.at)
    })
}

/// `UpdatePackageList`. The packages of each type that the new list has replace the old ones of
/// that type, where the GUID of a package is a part of its type. The list keeps its GUID.
extern "efiapi" fn update(_this: Address, handle: hii::List, from: Address) -> Status {
    let mut version = 0;
    let mut block = (0, 0);
    let mut start = 0;
    let made = serve(|s| {
        if from == 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        let list = s.packages.list(handle)?;
        let size = given(&s.reach, from)?;
        version = list.version;
        let kept = |reach: &Reach, old: &Package| !has_type(reach, (from, size), wide(LIST), old);
        let after = core::cell::Cell::new(0);
        block = build(s, list.at, |w| {
            w.packages(list.at, list.size, kept)?;
            after.set(w.length);
            w.packages(from, size, |_, _| true)
        })?;
        start = after.get();
        Ok(())
    });
    if made != Status::SUCCESS {
        return made;
    }
    // The program's own list may be another one by now, so the copy says what goes.
    let goes = |reach: &Reach, old: &Package| has_type(reach, block, start, old);
    tell(handle, news::REMOVE, wide(LIST), goes);
    let done = serve(|s| {
        // One of the functions may have changed the list or taken it away.
        let same = s.packages.list(handle).is_ok_and(|l| l.version == version);
        if same {
            replace(s, handle, block)
        } else {
            let _ = s.memory.free_pool(block.0);
            Err(Status::ABORTED)
        }
    });
    if done == Status::SUCCESS {
        tell(handle, news::ADD, start, |_, _| true);
    }
    done
}

/// Whether a program may ask for a kind with or without a GUID.
fn wants(reach: &Reach, kind: u8, guid: Address) -> Result<Option<Guid>, Status> {
    match (kind, guid) {
        (kind::GUID, _) => reach.load(guid).map(Some),
        (_, 0) => Ok(None),
        _ => Err(Status::INVALID_PARAMETER),
    }
}

/// Gives a program a size that it needs, or says that it has it. A size of 0 is allowed to have
/// no buffer.
pub(crate) fn fits(
    s: &mut State,
    size: Address,
    needed: u64,
    buffer: Address,
) -> Result<(), Status> {
    let room: u64 = s.reach.load(size)?;
    s.reach.can_store::<u64>(size)?;
    if room != 0 && buffer == 0 {
        return Err(Status::INVALID_PARAMETER);
    }
    let fits = needed <= room;
    if fits {
        s.reach.bytes_mut(buffer, needed)?;
    }
    s.reach.store(size, needed)?;
    fits.then_some(()).ok_or(Status::BUFFER_TOO_SMALL)
}

/// `ListPackageLists`.
extern "efiapi" fn lists(
    _this: Address,
    kind: u8,
    guid: Address,
    size: Address,
    buffer: Address,
) -> Status {
    serve(|s| {
        let guid = wants(&s.reach, kind, guid)?;
        let mut found = [0_u64; LISTS];
        let mut count: usize = 0;
        for list in s.packages.all() {
            let bytes = s.reach.bytes(list.at, list.size)?;
            let has = || packages::has_type(bytes, LIST, kind, guid.map(|guid| guid.0));
            if (kind == kind::ALL || has())
                && let Some(slot) = found.get_mut(count)
            {
                *slot = list.handle;
                count = count.saturating_add(1);
            }
        }
        // A wrong size or buffer comes before an empty answer.
        let room: u64 = s.reach.load(size)?;
        if room != 0 && buffer == 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        if count == 0 {
            return Err(Status::NOT_FOUND);
        }
        fits(s, size, wide(count).saturating_mul(8), buffer)?;
        let mut at = buffer;
        for handle in found.iter().take(count) {
            s.reach.store(at, *handle)?;
            at = at.saturating_add(8);
        }
        Ok(())
    })
}

/// `ExportPackageLists`. The functions are called only if the lists fit.
extern "efiapi" fn export(
    _this: Address,
    handle: hii::List,
    size: Address,
    buffer: Address,
) -> Status {
    let ready = |s: &mut State| {
        let room: u64 = s.reach.load(size)?;
        if room != 0 && buffer == 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        let sizes = s.packages.asked(handle).map(|list| list.size);
        match sizes.fold(0, u64::saturating_add) {
            0 => Err(Status::NOT_FOUND),
            needed => fits(s, size, needed, buffer),
        }
    };
    let mut room = 0_u64;
    let first = serve(|s| {
        room = s.reach.load(size)?;
        ready(s)
    });
    if first != Status::SUCCESS {
        return first;
    }
    let mut last = 0;
    while let Some(list) = with(|s| s.packages.asked(handle).find(|l| l.handle > last)) {
        last = list.handle;
        tell(last, news::EXPORT, wide(LIST), |_, _| true);
    }
    serve(|s| {
        // The functions may have changed how much there is.
        s.reach.store(size, room)?;
        ready(s)?;
        let mut at = buffer;
        for list in s.packages.asked(handle) {
            s.reach.copy(list.at, at, list.size)?;
            at = at.saturating_add(list.size);
        }
        Ok(())
    })
}

/// `RegisterPackageNotify`.
extern "efiapi" fn register(
    _this: Address,
    kind: u8,
    guid: Address,
    function: Address,
    what: u64,
    place: Address,
) -> Status {
    serve(|s| {
        s.reach.can_store::<u64>(place)?;
        let guid = wants(&s.reach, kind, guid)?;
        let known = matches!(what, news::NEW | news::REMOVE | news::EXPORT | news::ADD);
        if !known || !s.reach.is_code(function) {
            return Err(Status::INVALID_PARAMETER);
        }
        let handle = s.packages.number();
        let slot = s.packages.listeners.iter_mut().find(|slot| slot.is_none());
        *slot.ok_or(Status::OUT_OF_RESOURCES)? = Some(Listener {
            handle,
            kind,
            guid,
            news: what,
            function,
        });
        s.reach.store(place, handle)
    })
}

/// `UnregisterPackageNotify`.
extern "efiapi" fn unregister(_this: Address, handle: u64) -> Status {
    serve(|s| {
        let mut slots = s.packages.listeners.iter_mut();
        let slot = slots.find(|slot| slot.is_some_and(|slot| slot.handle == handle));
        slot.ok_or(Status::NOT_FOUND)?.take();
        Ok(())
    })
}

/// Goes through the keyboard layouts of all lists, each with its GUID, its place and its size,
/// until one of them gives an answer.
fn find_layout<T>(
    s: &State,
    mut look: impl FnMut(Guid, Address, u16) -> Option<T>,
) -> Result<Option<T>, Status> {
    for list in s.packages.all() {
        let bytes = s.reach.bytes(list.at, list.size)?;
        for found in packages::packages(bytes).filter(|p| p.kind == kind::KEYBOARD) {
            let at = list.at.saturating_add(wide(found.range.start));
            let package = bytes.get(found.range).unwrap_or_default();
            for (range, guid) in packages::layouts(package) {
                let size = u16::try_from(range.len()).unwrap_or(0);
                let answer = look(Guid(guid), at.saturating_add(wide(range.start)), size);
                if answer.is_some() {
                    return Ok(answer);
                }
            }
        }
    }
    Ok(None)
}

/// The room of a buffer whose size has 16 bits.
fn small_room(s: &State, size: Address, buffer: Address) -> Result<u16, Status> {
    let room: u16 = s.reach.load(size)?;
    s.reach.can_store::<u16>(size)?;
    if room != 0 && buffer == 0 {
        return Err(Status::INVALID_PARAMETER);
    }
    Ok(room)
}

/// `FindKeyboardLayouts`.
extern "efiapi" fn layouts(_this: Address, size: Address, buffer: Address) -> Status {
    serve(|s| {
        let room = small_room(s, size, buffer)?;
        let mut needed: u64 = 0;
        find_layout(s, |_, _, _| {
            needed = needed.saturating_add(16);
            None::<()>
        })?;
        if needed == 0 {
            return Err(Status::NOT_FOUND);
        }
        let short = u16::try_from(needed).map_err(|_| Status::OUT_OF_RESOURCES)?;
        if room < short {
            s.reach.store(size, short)?;
            return Err(Status::BUFFER_TOO_SMALL);
        }
        s.reach.bytes_mut(buffer, needed)?;
        s.reach.store(size, short)?;
        // Each GUID is stored before the next is looked for.
        for i in 0..needed >> 4 {
            let mut left = i;
            let guid = find_layout(s, |guid, _, _| match left.checked_sub(1) {
                Some(less) => {
                    left = less;
                    None
                }
                None => Some(guid),
            })?;
            let guid = guid.ok_or(Status::NOT_FOUND)?;
            s.reach.store(buffer.saturating_add(i << 4), guid)?;
        }
        Ok(())
    })
}

/// The place and the size of the keyboard layout with a GUID.
fn layout(s: &State, wanted: Guid) -> Result<(Address, u16), Status> {
    let found = find_layout(s, |guid, at, size| (guid == wanted).then_some((at, size)));
    found?.ok_or(Status::NOT_FOUND)
}

/// `GetKeyboardLayout`. Without a GUID it is the layout in use.
extern "efiapi" fn get_layout(
    _this: Address,
    guid: Address,
    size: Address,
    buffer: Address,
) -> Status {
    serve(|s| {
        let room = small_room(s, size, buffer)?;
        let (at, needed) = if guid == 0 {
            let (_, at, needed) = s.packages.layout.ok_or(Status::NOT_FOUND)?;
            (at, needed)
        } else {
            layout(s, s.reach.load(guid)?)?
        };
        if needed <= room {
            s.reach.copy(at, buffer, needed.into())?;
        }
        s.reach.store(size, needed)?;
        let fits = needed <= room;
        fits.then_some(()).ok_or(Status::BUFFER_TOO_SMALL)
    })
}

/// `SetKeyboardLayout`. The layout stays in use when its list goes.
extern "efiapi" fn set_layout(_this: Address, guid: Address) -> Status {
    serve(|s| {
        let guid: Guid = s.reach.load(guid)?;
        if s.packages.layout.is_some_and(|(old, _, _)| old == guid) {
            return Ok(());
        }
        let (from, size) = layout(s, guid)?;
        let to = s.memory.allocate_pool(Memory::BOOT_DATA, size.into())?;
        s.reach.copy(from, to, size.into())?;
        let old = s.packages.layout.replace((guid, to, size));
        if let Some((_, old, _)) = old {
            let _ = s.memory.free_pool(old);
        }
        s.events.signal_group(groups::KEYBOARD_LAYOUT);
        Ok(())
    })
}

/// `GetPackageListHandle`: the handle of the program that a list is for.
extern "efiapi" fn driver(_this: Address, handle: hii::List, place: Address) -> Status {
    serve(|s| {
        s.reach.can_store::<Handle>(place)?;
        let list = s.packages.list(handle);
        let list = list.map_err(|_| Status::INVALID_PARAMETER)?;
        s.reach.store(place, list.driver)
    })
}

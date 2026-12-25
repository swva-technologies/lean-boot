// SPDX-License-Identifier: MIT
//! Reading FAT volumes: files, directories, and paths of names.
//!
//! Which sectors hold what is decided by the proved cores behind [`lean_boot_fat`] and
//! [`lean_boot_names`]. Here those sectors are read. Parts of allocation tables are kept in a
//! cache of a fixed size.

use lean_boot_fat::{Next, Place, Root, Run, Volume, WINDOW};
use lean_boot_names::{Names, Wanted};

/// The bits of a sector's size: 4,096 bytes is the most.
const SECTOR: usize = 4096;
/// How many parts of allocation tables are kept.
const PARTS: usize = 8;
/// The most characters of a path from the root of a volume on.
pub const LONGEST: usize = 255;
/// The character between the names of a path.
pub const SEPARATOR: u16 = b'\\' as u16;

/// What can be read in blocks.
pub trait Blocks {
    /// The bytes of a block.
    fn block_size(&self) -> u32;
    /// How many there are.
    fn blocks(&self) -> u64;
    /// Fills whole blocks from `first` on.
    ///
    /// # Errors
    ///
    /// They are not all there, or the disk has failed.
    fn read(&mut self, first: u64, to: &mut [u8]) -> Result<(), Broken>;
}

/// Blocks could not be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Broken;

/// Why something could not be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Problem {
    /// The disk has failed.
    Disk,
    /// The volume contradicts itself.
    Corrupt,
}

impl From<Broken> for Problem {
    fn from(_: Broken) -> Self {
        Self::Disk
    }
}

/// What a part of the cache holds: blocks of a disk, from one on, and how many bytes.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Key {
    disk: usize,
    first: u64,
    bytes: usize,
}

/// The bytes that a [`Cache`] tells of.
pub struct Room {
    parts: [[u8; WINDOW]; PARTS],
    sector: [u8; SECTOR],
}

impl Room {
    /// Room for a cache. All of it is zero, so that it takes no place in the image file.
    pub const EMPTY: Self = Self {
        parts: [[0; WINDOW]; PARTS],
        sector: [0; SECTOR],
    };
}

/// What there is of parts of allocation tables, and of the last block of which a file needed only
/// a part. The bytes are in a [`Room`].
pub struct Cache {
    keys: [Option<Key>; PARTS],
    /// The place that is used next. The parts are given up in the order in which they came.
    turn: usize,
    key: Option<Key>,
}

impl Cache {
    /// An empty one.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            keys: [None; PARTS],
            turn: 0,
            key: None,
        }
    }

    /// Forgets what is known of a disk, because it was written to.
    pub fn forget(&mut self, disk: usize) {
        for key in self.keys.iter_mut().chain([&mut self.key]) {
            *key = key.filter(|key| key.disk != disk);
        }
    }
}

impl Default for Cache {
    fn default() -> Self {
        Self::new()
    }
}

/// Reads some blocks to a place, unless they are there already.
fn fill(
    disk: &mut impl Blocks,
    key: Key,
    held: &mut Option<Key>,
    place: &mut [u8],
) -> Result<(), Problem> {
    if *held != Some(key) {
        *held = None;
        let to = place.get_mut(..key.bytes).ok_or(Problem::Corrupt)?;
        disk.read(key.first, to)?;
        *held = Some(key);
    }
    Ok(())
}

/// A disk, and what is known of it.
pub struct Reader<'r, B> {
    /// The disk.
    pub disk: &'r mut B,
    /// The cache of all disks.
    pub cache: &'r mut Cache,
    /// Its bytes.
    pub room: &'r mut Room,
    /// The number of the disk in the cache.
    pub number: usize,
}

impl<B: Blocks> Reader<'_, B> {
    /// A part of an allocation table, by its place in the cache.
    fn part(&mut self, first: u64, bytes: usize) -> Result<usize, Problem> {
        let key = Key {
            disk: self.number,
            first,
            bytes,
        };
        let known = self.cache.keys.iter().position(|k| *k == Some(key));
        if let Some(place) = known {
            return Ok(place);
        }
        let place = self.cache.turn;
        self.cache.turn = place.wrapping_add(1).checked_rem(PARTS).unwrap_or(0);
        let held = self.cache.keys.get_mut(place).ok_or(Problem::Corrupt)?;
        let part = self.room.parts.get_mut(place).ok_or(Problem::Corrupt)?;
        fill(self.disk, key, held, part)?;
        Ok(place)
    }

    /// A block of which only a part is needed.
    fn block(&mut self, first: u64) -> Result<&[u8], Problem> {
        let key = Key {
            disk: self.number,
            first,
            bytes: self.disk.block_size() as usize,
        };
        let sector = &mut self.room.sector;
        fill(self.disk, key, &mut self.cache.key, sector)?;
        sector.get(..key.bytes).ok_or(Problem::Corrupt)
    }

    /// Reads bytes that start inside a block, or end inside one, or both. All whole blocks among
    /// them are read at once, right to where they belong.
    fn bytes(&mut self, mut first: u64, skip: usize, mut to: &mut [u8]) -> Result<(), Problem> {
        let size = self.disk.block_size() as usize;
        if skip != 0 {
            let block = self.block(first)?.get(skip..).ok_or(Problem::Corrupt)?;
            let (now, later) = to.split_at_mut(block.len().min(to.len()));
            now.copy_from_slice(block.get(..now.len()).unwrap_or_default());
            (first, to) = (first.saturating_add(1), later);
        }
        let part = to.len().checked_rem(size).unwrap_or(0);
        let (whole, rest) = to.split_at_mut(to.len().saturating_sub(part));
        if !whole.is_empty() {
            self.disk.read(first, whole)?;
        }
        if !rest.is_empty() {
            let blocks = whole.len().checked_div(size).unwrap_or(0);
            let block = self.block(first.saturating_add(blocks as u64))?;
            rest.copy_from_slice(block.get(..rest.len()).ok_or(Problem::Corrupt)?);
        }
        Ok(())
    }
}

/// A FAT volume.
#[derive(Clone, Debug)]
pub struct Fat {
    volume: Volume,
    /// The first block of the disk that is in the volume.
    first: u64,
}

/// A file, or a directory other than the root, as its directory describes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    /// Its first cluster, or `None` for the root.
    pub cluster: Option<u64>,
    /// Its size, which is 0 for a directory.
    pub size: u64,
    /// What it is, as bits.
    pub attributes: u64,
    /// When it was made, last written and last read: each the date times 65,536, and the time.
    pub times: [u64; 3],
}

impl Entry {
    /// The root directory, which has no entry anywhere.
    pub const ROOT: Self = Self {
        cluster: None,
        size: 0,
        attributes: lean_boot_names::DIRECTORY,
        times: [0; 3],
    };

    /// The one that was found last.
    #[must_use]
    pub const fn of(names: &Names) -> Self {
        Self {
            cluster: Some(names.first()),
            size: names.size(),
            attributes: names.attributes(),
            times: names.times(),
        }
    }

    /// Whether it is a directory.
    #[must_use]
    pub const fn is_directory(&self) -> bool {
        self.attributes & lean_boot_names::DIRECTORY != 0
    }
}

impl Fat {
    /// Reads the first block of so many. `None` if there is no FAT volume in them.
    ///
    /// # Errors
    ///
    /// The disk has failed.
    pub fn open(
        reader: &mut Reader<'_, impl Blocks>,
        first: u64,
        blocks: u64,
    ) -> Result<Option<Self>, Problem> {
        let volume = Volume::open(reader.block(first)?, blocks);
        Ok(volume.map(|volume| Self { volume, first }))
    }

    /// The first block of the disk that is in it.
    #[must_use]
    pub const fn first(&self) -> u64 {
        self.first
    }

    /// How it is laid out.
    #[must_use]
    pub const fn volume(&self) -> &Volume {
        &self.volume
    }

    /// Reads bytes of a file, as many as there is place for and as there are. `from` is where an
    /// earlier read of the same file ended. Gives how many it read, and where it ended.
    ///
    /// # Errors
    ///
    /// Not all could be read.
    pub fn read(
        &mut self,
        reader: &mut Reader<'_, impl Blocks>,
        (cluster, size): (u64, u64),
        from: Option<Place>,
        offset: u64,
        to: &mut [u8],
    ) -> Result<(usize, Place), Problem> {
        let what = What::File {
            cluster,
            size,
            from,
            offset,
            length: to.len() as u64,
        };
        self.follow(reader, what, Some(to))
    }

    /// Reads a directory, or only finds out how many bytes it has.
    ///
    /// # Errors
    ///
    /// Not all could be read, or it has more bytes than there is place for.
    pub fn directory(
        &mut self,
        reader: &mut Reader<'_, impl Blocks>,
        cluster: Option<u64>,
        to: Option<&mut [u8]>,
    ) -> Result<usize, Problem> {
        let first = match (cluster, self.volume.root()) {
            (Some(cluster), _) | (None, Root::Chain(cluster)) => cluster,
            (None, Root::Fixed { sector, sectors }) => {
                let bytes = sectors.saturating_mul(self.volume.sector());
                let bytes = usize::try_from(bytes).map_err(|_| Problem::Corrupt)?;
                if let Some(to) = to {
                    let to = to.get_mut(..bytes).ok_or(Problem::Corrupt)?;
                    reader.bytes(self.first.saturating_add(sector), 0, to)?;
                }
                return Ok(bytes);
            }
        };
        let read = self.follow(reader, What::Directory(first), to)?;
        Ok(read.0)
    }

    /// Does what the core says until it says that this was all.
    fn follow(
        &mut self,
        reader: &mut Reader<'_, impl Blocks>,
        what: What,
        mut to: Option<&mut [u8]>,
    ) -> Result<(usize, Place), Problem> {
        let sector = self.volume.sector();
        let mut walk = match what {
            What::Directory(first) => self.volume.directory(first),
            What::File {
                cluster,
                size,
                from,
                offset,
                length,
            } => self.volume.file(cluster, size, from, offset, length),
        };
        let mut done: usize = 0;
        // The part of the table that was asked for last.
        let mut held: Option<(u64, u64, usize)> = None;
        loop {
            let place = held.map(|(number, first, bytes)| {
                let place = reader.part(first, bytes)?;
                Ok::<_, Problem>((number, place, bytes))
            });
            let part = place.transpose()?.and_then(|(number, place, bytes)| {
                Some((number, reader.room.parts.get(place)?.get(..bytes)?))
            });
            match walk.next(part) {
                Next::Finished => return Ok((done, walk.place())),
                Next::Refused => return Err(Problem::Corrupt),
                Next::Table {
                    number,
                    sector: first,
                    sectors,
                } => {
                    let bytes = usize::try_from(sectors.saturating_mul(sector));
                    let bytes = bytes.map_err(|_| Problem::Corrupt)?;
                    held = Some((number, self.first.saturating_add(first), bytes));
                }
                Next::Run(Run {
                    sector: first,
                    skip,
                    bytes,
                    ..
                }) => {
                    let sizes = (usize::try_from(skip), usize::try_from(bytes));
                    let (Ok(skip), Ok(bytes)) = sizes else {
                        return Err(Problem::Corrupt);
                    };
                    let end = done.checked_add(bytes).ok_or(Problem::Corrupt)?;
                    if let Some(to) = &mut to {
                        let to = to.get_mut(done..end).ok_or(Problem::Corrupt)?;
                        reader.bytes(self.first.saturating_add(first), skip, to)?;
                    }
                    done = end;
                }
            }
        }
    }
}

/// What to read.
#[derive(Clone, Copy)]
enum What {
    File {
        cluster: u64,
        size: u64,
        from: Option<Place>,
        offset: u64,
        length: u64,
    },
    Directory(u64),
}

/// Finds a name in a directory. Then it is the last one that `names` has found.
pub fn look_up(names: &mut Names, directory: &[u8], wide: bool, name: &[u16]) -> bool {
    let mut slot = 0;
    while names.next(directory, wide, Wanted::Files, slot) {
        if names.is(name) {
            return true;
        }
        slot = names.slot().saturating_add(1);
    }
    false
}

/// A path from the root of a volume on: names with one separator before each, and neither `.` nor
/// `..` among them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Path {
    units: [u16; LONGEST],
    length: usize,
}

/// A path is too long, or goes above the root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BadPath;

impl Path {
    /// That of the root.
    pub const ROOT: Self = Self {
        units: [0; LONGEST],
        length: 0,
    };

    /// Its characters.
    #[must_use]
    pub fn get(&self) -> &[u16] {
        self.units.get(..self.length).unwrap_or_default()
    }

    /// Its names.
    pub fn names(&self) -> impl Iterator<Item = &[u16]> {
        parts(self.get())
    }

    /// Goes on from here to what a program names.
    ///
    /// # Errors
    ///
    /// The path is too long, or goes above the root.
    pub fn go(mut self, name: &[u16]) -> Result<Self, BadPath> {
        const DOT: u16 = b'.' as u16;
        if name.first() == Some(&SEPARATOR) {
            self = Self::ROOT;
        }
        for name in parts(name) {
            match name {
                [DOT] => {}
                [DOT, DOT] => {
                    let start = self.get().iter().rposition(|unit| *unit == SEPARATOR);
                    self.length = start.ok_or(BadPath)?;
                }
                _ => {
                    let start = self.length.checked_add(1).ok_or(BadPath)?;
                    let end = start.checked_add(name.len()).ok_or(BadPath)?;
                    let place = self.units.get_mut(self.length..end).ok_or(BadPath)?;
                    let (first, rest) = place.split_first_mut().ok_or(BadPath)?;
                    *first = SEPARATOR;
                    rest.copy_from_slice(name);
                    self.length = end;
                }
            }
        }
        // What was there before matters to nobody.
        self.units.get_mut(self.length..).ok_or(BadPath)?.fill(0);
        Ok(self)
    }
}

/// What lies between separators.
fn parts(path: &[u16]) -> impl Iterator<Item = &[u16]> {
    let parts = path.split(|unit| *unit == SEPARATOR);
    parts.filter(|part| !part.is_empty())
}

// SPDX-License-Identifier: MIT
//! The console as programs see it: the protocols for text (UEFI 2.11, sections 12.2 to 12.4).
//!
//! There is one, on the first virtio console. Without one, text goes to the debug console, and no
//! key ever comes.

use lean_boot::events::Events;
use lean_boot::ring::Line as Waiting;
use lean_boot::text::{COLUMNS, Line, ROWS, Screen};
use lean_boot_device::Keys;
use lean_boot_uefi::devices::{
    InputKey, KeyData, OutputMode, TEXT_INPUT, TEXT_INPUT_EX, TEXT_OUTPUT, TextInput, TextInputEx,
    TextOutput,
};
use lean_boot_uefi::{Address, EVENT_NOTIFY_SIGNAL, Event, Status, tpl};

use crate::devices::{Path, name, publish};
use crate::protocols::{install, protocol};
use crate::registers::Console;
use crate::services::serve;
use crate::state::{State, with};
use crate::{calls, processor, system, time};

/// How many keys can wait to be read.
const KEYS: usize = 64;
/// How many functions can be told of keys.
const TOLD: usize = 8;
/// How long an escape character may be alone before it is the key, in milliseconds. Terminals
/// send the rest of a key right after it.
const ALONE: u64 = 100;
/// How long the console may send nothing while text waits, in milliseconds.
const PATIENCE: u64 = 1000;
/// The longest string that is printed, in characters.
const LONGEST: u64 = 1 << 20;
/// `EFI_TOGGLE_STATE_VALID`.
const TOGGLES_VALID: u8 = 0x80;

/// A function that a program wants to be called for a key.
#[derive(Clone, Copy)]
struct Registration {
    /// What programs know it by.
    number: u64,
    key: KeyData,
    function: Address,
}

impl Registration {
    /// Whether it is for this key, with this held down and this switched on.
    fn is_for(&self, key: &KeyData) -> bool {
        let parts = |k: &KeyData| (k.key.scan, k.key.char, k.shift, k.toggle);
        parts(&self.key) == parts(key)
    }
}

/// `EFI_SHIFT_STATE_VALID` says no more than that the other bits count, and so does
/// [`TOGGLES_VALID`].
const SHIFTS_VALID: u32 = 1 << 31;

/// What the firmware remembers of the console.
pub(crate) struct Terminal {
    screen: Screen,
    /// What has come in of a key, and when it is complete as it is.
    begun: Keys,
    due: Option<u64>,
    /// Keys that nobody has read.
    keys: Waiting<InputKey, KEYS>,
    /// Keys of which functions are to be told.
    to_tell: Waiting<InputKey, KEYS>,
    registered: [Option<Registration>; TOLD],
    registrations: u64,
    /// The event that says that there are keys, and the one that calls the functions.
    ready: Event,
    telling: Event,
    /// Whether the console has let text wait for too long. Until it takes some again, nobody waits
    /// for it.
    behind: bool,
    /// The addresses of the protocols and of the mode.
    input: Address,
    input_ex: Address,
    output: Address,
    mode: Address,
}

impl Terminal {
    /// One that has no protocols yet.
    pub(crate) fn new() -> Self {
        Self {
            screen: Screen::default(),
            begun: Keys::default(),
            due: None,
            keys: Waiting::default(),
            to_tell: Waiting::default(),
            registered: [None; TOLD],
            registrations: 0,
            ready: 0,
            telling: 0,
            behind: false,
            input: 0,
            input_ex: 0,
            output: 0,
            mode: 0,
        }
    }

    /// When a key that has begun is taken as it is.
    pub(crate) const fn due(&self) -> Option<u64> {
        self.due
    }

    /// Whether an event is the one that waits for keys.
    pub(crate) const fn is_for_keys(&self, event: Event) -> bool {
        self.ready == event
    }

    /// Whether there are keys to read.
    pub(crate) fn has_keys(&self) -> bool {
        !self.keys.is_empty()
    }

    /// Takes a byte that has come in. Says whether a key is complete.
    pub(crate) fn byte(&mut self, byte: u8, now: u64) -> bool {
        let key = self.begun.take(byte);
        let alone = processor::frequency().saturating_mul(ALONE);
        let alone = alone.checked_div(1000).unwrap_or(0);
        self.due = self.begun.waits().then(|| now.saturating_add(alone));
        self.keep(key)
    }

    /// Keeps a key. One that comes when there is no room is lost.
    fn keep(&mut self, key: Option<lean_boot_device::Key>) -> bool {
        let Some(key) = key else {
            return false;
        };
        let key = InputKey {
            scan: key.scan,
            char: key.char,
        };
        if self.wanted(alone(key)).next().is_some() {
            self.to_tell.push(key);
        }
        self.keys.push(key)
    }

    /// The functions that are to be told of a key.
    fn wanted(&self, key: KeyData) -> impl Iterator<Item = Registration> + use<> {
        let all = self.registered.into_iter().flatten();
        all.filter(move |r| r.is_for(&key))
    }

    /// Signals that keys have come.
    pub(crate) fn tell(&self, events: &mut Events) {
        let _ = events.signal(self.ready);
        if !self.to_tell.is_empty() {
            let _ = events.signal(self.telling);
        }
    }

    /// Takes a key as it is, if nothing more has come of it in time.
    pub(crate) fn expire(&mut self, now: u64, events: &mut Events) {
        if self.due.is_some_and(|due| due <= now) {
            self.due = None;
            let key = self.begun.quiet();
            if self.keep(key) {
                self.tell(events);
            }
        }
    }

    /// Forgets the functions in memory that is taken back.
    pub(crate) fn forget_within(&mut self, start: u64, end: u64) {
        for place in &mut self.registered {
            if place.is_some_and(|r| (start..end).contains(&r.function)) {
                *place = None;
            }
        }
    }
}

/// Gives programs the protocols, and puts them into the system table.
pub(crate) fn make(s: &mut State) -> Result<(), Status> {
    let any = |_| true;
    let told = told_of_key as extern "efiapi" fn(Event, Address);
    let told = (told as *const ()).expose_provenance() as Address;
    let ready = s.events.create(0, 0, 0, 0, None, any)?;
    let telling = (EVENT_NOTIFY_SIGNAL, tpl::CALLBACK);
    let telling = s.events.create(telling.0, telling.1, told, 0, None, any)?;
    let mode = publish(s, mode(&Screen::default()))?;
    let input = TextInput {
        reset: reset_input,
        read_key,
        wait_for_key: ready,
    };
    let input = publish(s, input)?;
    let input_ex = TextInputEx {
        reset: reset_input,
        read_key: read_key_ex,
        wait_for_key: ready,
        set_state,
        register_key_notify,
        unregister_key_notify,
    };
    let input_ex = publish(s, input_ex)?;
    let output = TextOutput {
        reset,
        output: output_string,
        test: test_string,
        query_mode,
        set_mode,
        set_attribute,
        clear,
        set_cursor,
        show_cursor,
        mode,
    };
    let output = publish(s, output)?;
    s.devices.terminal = Terminal {
        ready,
        telling,
        input,
        input_ex,
        output,
        mode,
        ..Terminal::new()
    };
    let base = s.devices.console.as_ref().map(|console| console.interface);
    let handle = match base {
        Some(base) => name(s, output, TEXT_OUTPUT, &Path::new(base))?,
        None => install(s, None, protocol(TEXT_OUTPUT), output)?,
    };
    for (guid, interface) in [(TEXT_INPUT, input), (TEXT_INPUT_EX, input_ex)] {
        install(s, Some(handle), protocol(guid), interface)?;
    }
    system::set_console(s, handle, input, output)
}

/// Sends bytes to the console. If it does not take them in time, the rest is lost.
fn send(s: &mut State, mut bytes: &[u8]) -> Result<(), Status> {
    let State {
        events,
        clock,
        devices,
        ..
    } = s;
    if devices.console.is_none() {
        Console::send(bytes);
        return Ok(());
    }
    let mut end = None;
    while let Some(console) = devices.console.as_mut().filter(|c| c.driver.works()) {
        let taken = console.driver.write(bytes);
        bytes = bytes.get(taken..).unwrap_or_default();
        if bytes.is_empty() {
            devices.terminal.behind = false;
            return Ok(());
        }
        if taken != 0 || end.is_none() {
            end = Some(clock.after(PATIENCE));
        }
        let end = end.unwrap_or(0);
        if devices.terminal.behind || !time::nap(events, clock, devices, end) {
            devices.terminal.behind = true;
            break;
        }
    }
    Err(Status::DEVICE_ERROR)
}

/// Waits until all that was printed is sent, or the console does not go on.
pub(crate) fn flush(s: &mut State) {
    let end = s.clock.after(PATIENCE);
    while let Some(console) = &mut s.devices.console {
        if console.driver.go_on()
            || s.devices.terminal.behind
            || !time::nap(&mut s.events, &mut s.clock, &mut s.devices, end)
        {
            break;
        }
    }
}

/// Prints the last line there is. The debug console has it already.
pub(crate) fn say_last(text: &str) {
    with(|s| {
        if s.devices.console.is_some() {
            let _ = send(s, text.as_bytes());
        }
        flush(s);
    });
}

/// The mode as programs see it.
fn mode(screen: &Screen) -> OutputMode {
    OutputMode {
        most: 1,
        mode: 0,
        attribute: screen.attribute.into(),
        column: i32::try_from(screen.column).unwrap_or(0),
        row: i32::try_from(screen.row).unwrap_or(0),
        cursor: screen.cursor.into(),
        padding: [0; 3],
    }
}

/// Does something on the screen, and shows programs where the cursor is then.
fn draw(this: Address, work: impl FnOnce(&mut Screen, &mut Line) -> Result<(), Status>) -> Status {
    serve(|s| {
        check_output(s, this)?;
        let mut out = Line::default();
        work(&mut s.devices.terminal.screen, &mut out)?;
        show_mode(s)?;
        send(s, out.bytes())
    })
}

fn check_output(s: &State, this: Address) -> Result<(), Status> {
    if s.devices.terminal.output == this {
        Ok(())
    } else {
        Err(Status::INVALID_PARAMETER)
    }
}

fn show_mode(s: &mut State) -> Result<(), Status> {
    let mode = mode(&s.devices.terminal.screen);
    s.reach.store(s.devices.terminal.mode, mode)
}

/// Starts a console again that has failed.
fn revive(s: &mut State) -> Result<(), Status> {
    match &mut s.devices.console {
        Some(console) if !console.driver.works() => {
            let restarted = console.driver.restart();
            restarted.map_err(|_| Status::DEVICE_ERROR)
        }
        _ => Ok(()),
    }
}

/// `Reset` of the output. Like that of the input, it brings a console back that has failed.
extern "efiapi" fn reset(this: Address, _extended: u8) -> Status {
    let revived = serve(|s| {
        check_output(s, this)?;
        revive(s)
    });
    if revived != Status::SUCCESS {
        return revived;
    }
    draw(this, |screen, out| {
        screen.reset(out);
        Ok(())
    })
}

/// Goes through the characters of a string, a part at a time.
fn each_part(
    s: &mut State,
    text: Address,
    mut work: impl FnMut(&mut State, &[u16]) -> Result<(), Status>,
) -> Result<(), Status> {
    let mut done: u64 = 0;
    while done < LONGEST {
        let (part, count) = s.reach.text(text.saturating_add(done << 1))?;
        let part = part.get(..count).unwrap_or_default();
        let length = part.iter().position(|&unit| unit == 0);
        work(s, part.get(..length.unwrap_or(count)).unwrap_or_default())?;
        if length.is_some() {
            return Ok(());
        }
        done = done.saturating_add(count as u64);
    }
    Err(Status::INVALID_PARAMETER)
}

/// `OutputString`.
extern "efiapi" fn output_string(this: Address, text: Address) -> Status {
    serve(|s| {
        check_output(s, this)?;
        // Nothing is printed of a string that has no end.
        each_part(s, text, |_, _| Ok(()))?;
        let mut known = true;
        let printed = each_part(s, text, |s, part| {
            let mut out = Line::default();
            for &unit in part {
                known &= s.devices.terminal.screen.put(unit, &mut out);
            }
            send(s, out.bytes())
        });
        show_mode(s)?;
        printed?;
        if known {
            Ok(())
        } else {
            Err(Status::WARN_UNKNOWN_GLYPH)
        }
    })
}

/// `TestString`.
extern "efiapi" fn test_string(this: Address, text: Address) -> Status {
    serve(|s| {
        check_output(s, this)?;
        each_part(s, text, |_, part| {
            if part.iter().all(|&unit| lean_boot::text::is_known(unit)) {
                Ok(())
            } else {
                Err(Status::UNSUPPORTED)
            }
        })
    })
}

/// `QueryMode`. There is one mode.
extern "efiapi" fn query_mode(this: Address, mode: u64, columns: Address, rows: Address) -> Status {
    serve(|s| {
        check_output(s, this)?;
        s.reach.can_store::<u64>(columns)?;
        s.reach.can_store::<u64>(rows)?;
        let known = mode == 0;
        let size = |size: u32| if known { u64::from(size) } else { 0 };
        s.reach.store(columns, size(COLUMNS))?;
        s.reach.store(rows, size(ROWS))?;
        known.then_some(()).ok_or(Status::UNSUPPORTED)
    })
}

/// `SetMode`, which clears the screen.
extern "efiapi" fn set_mode(this: Address, mode: u64) -> Status {
    draw(this, |screen, out| {
        if mode != 0 {
            return Err(Status::UNSUPPORTED);
        }
        screen.clear(out);
        Ok(())
    })
}

/// `SetAttribute`.
extern "efiapi" fn set_attribute(this: Address, attribute: u64) -> Status {
    draw(this, |screen, out| {
        let set = screen.color(attribute, out);
        set.then_some(()).ok_or(Status::UNSUPPORTED)
    })
}

/// `ClearScreen`.
extern "efiapi" fn clear(this: Address) -> Status {
    draw(this, |screen, out| {
        screen.clear(out);
        Ok(())
    })
}

/// `SetCursorPosition`.
extern "efiapi" fn set_cursor(this: Address, column: u64, row: u64) -> Status {
    draw(this, |screen, out| {
        let gone = screen.go(column, row, out);
        gone.then_some(()).ok_or(Status::UNSUPPORTED)
    })
}

/// `EnableCursor`.
extern "efiapi" fn show_cursor(this: Address, visible: u8) -> Status {
    draw(this, |screen, out| {
        screen.show(visible != 0, out);
        Ok(())
    })
}

/// Whether this is the address of a protocol for input.
fn check_input(s: &State, this: Address) -> Result<(), Status> {
    let terminal = &s.devices.terminal;
    if this != 0 && (this == terminal.input || this == terminal.input_ex) {
        Ok(())
    } else {
        Err(Status::INVALID_PARAMETER)
    }
}

/// `Reset` of the input. It forgets the keys that nobody has read, and tries a console again that
/// has failed.
extern "efiapi" fn reset_input(this: Address, _extended: u8) -> Status {
    serve(|s| {
        check_input(s, this)?;
        s.devices.listen(&mut s.events);
        let terminal = &mut s.devices.terminal;
        (terminal.keys, terminal.begun, terminal.due) = Default::default();
        revive(s)
    })
}

/// Takes the first key that nobody has read.
fn next_key(s: &mut State) -> Result<InputKey, Status> {
    s.devices.listen(&mut s.events);
    s.devices.terminal.keys.pop().ok_or(Status::NOT_READY)
}

/// `ReadKeyStroke`.
extern "efiapi" fn read_key(this: Address, place: Address) -> Status {
    serve(|s| {
        check_input(s, this)?;
        s.reach.can_store::<InputKey>(place)?;
        let key = next_key(s)?;
        s.reach.store(place, key)
    })
}

/// A key with nothing held down or switched on. A terminal does not tell.
const fn alone(key: InputKey) -> KeyData {
    KeyData {
        key,
        shift: 0,
        toggle: 0,
        padding: [0; 3],
    }
}

/// `ReadKeyStrokeEx`. Without a key, the place gets zeros.
extern "efiapi" fn read_key_ex(this: Address, place: Address) -> Status {
    serve(|s| {
        check_input(s, this)?;
        s.reach.can_store::<KeyData>(place)?;
        let key = next_key(s);
        let shown = key.unwrap_or(InputKey { scan: 0, char: 0 });
        s.reach.store(place, alone(shown))?;
        key.map(|_| ())
    })
}

/// `SetState`. There is nothing to switch, so what is asked for is only looked at.
extern "efiapi" fn set_state(this: Address, state: Address) -> Status {
    serve(|s| {
        check_input(s, this)?;
        if s.reach.load::<u8>(state)? & TOGGLES_VALID == 0 {
            return Err(Status::UNSUPPORTED);
        }
        Ok(())
    })
}

/// `RegisterKeyNotify`. The same function for the same key is registered once. As in EDK II, a
/// key with something held down can be asked for, though a terminal never tells of one.
extern "efiapi" fn register_key_notify(
    this: Address,
    data: Address,
    function: Address,
    place: Address,
) -> Status {
    serve(|s| {
        check_input(s, this)?;
        let mut wanted: KeyData = s.reach.load(data)?;
        wanted.shift &= !SHIFTS_VALID;
        wanted.toggle &= !TOGGLES_VALID;
        s.reach.can_store::<u64>(place)?;
        if !s.reach.is_code(function) {
            return Err(Status::INVALID_PARAMETER);
        }
        let terminal = &mut s.devices.terminal;
        let known = terminal.wanted(wanted).find(|r| r.function == function);
        let number = if let Some(same) = known {
            same.number
        } else {
            let free = terminal.registered.iter_mut().find(|r| r.is_none());
            let free = free.ok_or(Status::OUT_OF_RESOURCES)?;
            terminal.registrations = terminal.registrations.saturating_add(1);
            *free = Some(Registration {
                number: terminal.registrations,
                key: wanted,
                function,
            });
            terminal.registrations
        };
        s.reach.store(place, number)
    })
}

/// `UnregisterKeyNotify`.
extern "efiapi" fn unregister_key_notify(this: Address, number: u64) -> Status {
    serve(|s| {
        check_input(s, this)?;
        let mut all = s.devices.terminal.registered.iter_mut();
        let found = all.find(|r| r.is_some_and(|r| r.number == number));
        *found.ok_or(Status::INVALID_PARAMETER)? = None;
        Ok(())
    })
}

/// The firmware's own function of an event: tells the functions of programs of the keys that
/// have come. It runs at `TPL_CALLBACK`, and so do they.
extern "efiapi" fn told_of_key(_event: Event, _context: Address) {
    while let Some(key) = with(|s| s.devices.terminal.to_tell.pop()) {
        // A function may take itself or others away, so each is looked for again.
        let key = alone(key);
        for i in 0..TOLD {
            let wanted = with(|s| {
                let place = s.devices.terminal.registered.get(i).copied().flatten();
                place.filter(|r| r.is_for(&key))
            });
            if let Some(registration) = wanted {
                calls::tell_of_key(registration.function, &key);
            }
        }
    }
}

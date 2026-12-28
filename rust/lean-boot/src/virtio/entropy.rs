// SPDX-License-Identifier: MIT
//! Sources of entropy (section 5.4).

use lean_boot_device::Kind;
use lean_boot_queue::Received;

use super::{Bus, PAGE, Problem, Progress, Ring, SPARE, begin, negotiate, reset, set_up};

/// The bytes of the area: one page, for the queue and a buffer.
pub const AREA: u32 = PAGE;
/// The bytes of the buffer.
const ROOM: u32 = PAGE - SPARE;

/// A source of entropy.
pub struct Entropy<B> {
    bus: B,
    /// Gone after the device has failed, until it is started again.
    ring: Option<Ring>,
    /// Whether the device has a request.
    asked: bool,
}

impl<B: Bus> Entropy<B> {
    /// Starts a device whose area has at least [`AREA`] bytes.
    ///
    /// # Errors
    ///
    /// The device cannot be used.
    pub fn start(mut bus: B) -> Result<Self, Problem> {
        let ring = set_up(&mut bus, Self::begin)?;
        Ok(Self {
            bus,
            ring: Some(ring),
            asked: false,
        })
    }

    fn begin(bus: &mut B) -> Result<Ring, Problem> {
        negotiate(bus, Kind::Entropy)?;
        bus.clear(0, AREA);
        let ring = Ring::start(bus, 0, 0, true)?;
        begin(bus);
        Ok(ring)
    }

    /// Starts the device again, if it has failed.
    ///
    /// # Errors
    ///
    /// It cannot be used.
    pub fn restart(&mut self) -> Result<(), Problem> {
        if self.ring.is_none() {
            self.ring = Some(set_up(&mut self.bus, Self::begin)?);
        }
        Ok(())
    }

    /// Resets the device, and uses it no more until it is started again.
    pub fn stop(&mut self) {
        self.ring = None;
        self.asked = false;
        let _ = reset(&mut self.bus);
        self.bus.clear(SPARE, ROOM);
    }

    /// The device's registers and memory.
    pub const fn bus(&mut self) -> &mut B {
        &mut self.bus
    }

    /// Fills `out` from `done` on. It is called again until all of it is there.
    pub fn fill(&mut self, out: &mut [u8], done: &mut usize) -> Progress {
        let filled = self.go_on(out, done);
        if filled.is_none() {
            self.stop();
        }
        match filled {
            None => Progress::Failed,
            Some(()) if self.asked => Progress::Waiting,
            Some(()) => Progress::Done,
        }
    }

    /// `None` if the device cannot be believed any more.
    fn go_on(&mut self, out: &mut [u8], done: &mut usize) -> Option<()> {
        let ring = self.ring.as_mut()?;
        if self.asked {
            let length = match ring.receive(&mut self.bus) {
                Received::Nothing => return Some(()),
                // A device that gives nothing would be asked for ever.
                Received::Broken | Received::Done { length: 0, .. } => return None,
                Received::Done { length, .. } => length,
            };
            self.asked = false;
            let rest = out.get_mut(*done..)?;
            let part = rest.len().min(usize::try_from(length).ok()?);
            self.bus.get(SPARE, rest.get_mut(..part)?);
            // The bytes are secret from now on, so far as this side can see to it.
            self.bus.clear(SPARE, ROOM);
            *done = done.saturating_add(part);
        }
        let left = out.len().saturating_sub(*done);
        let left = u32::try_from(left).unwrap_or(ROOM).min(ROOM);
        if left != 0 {
            ring.send(&mut self.bus, [(SPARE, left)], left).ok()?;
            ring.notify(&mut self.bus);
            self.asked = true;
        }
        Some(())
    }
}

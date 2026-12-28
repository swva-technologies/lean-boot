// SPDX-License-Identifier: MIT
//! Consoles (section 5.3): one port, with a queue for each direction.
//!
//! **Output is batched by the device's own pace.** What is written goes out at once if the
//! device has nothing to do. While it is busy, more is only collected, and goes out together
//! when the device is done. So a program that writes one character at a time does not cost one
//! trip to the monitor for each.

use lean_boot_device::Kind;
use lean_boot_queue::{REQUESTS, Received};

use super::{Bus, PAGE, Problem, Ring, SPARE, begin, negotiate, reset, set_up};

/// The bytes of the area: a page for each queue, and one for what is sent.
pub const AREA: u32 = 3 * PAGE;

/// The queues' numbers, and where their pages are.
const RECEIVE: (u32, u32) = (0, 0);
const SEND: (u32, u32) = (1, PAGE);
/// The buffers for what comes in: how many, where, and how many bytes each has.
const INPUTS: usize = 16;
const INPUTS_AT: u32 = SPARE;
const INPUT: u32 = 64;
const _: () = assert!(INPUTS << 6 == (PAGE - INPUTS_AT) as usize && INPUTS <= REQUESTS);
/// The same for what goes out.
const OUTPUTS: usize = 4;
const OUTPUTS_AT: u32 = 2 * PAGE;
const OUTPUT: u32 = 1024;
const _: () = assert!(OUTPUT as usize * OUTPUTS == PAGE as usize);

/// The two queues, and what the device has.
struct Rings {
    receive: Ring,
    send: Ring,
    /// The request that each buffer for input is in, or 0.
    inputs: [u64; INPUTS],
    /// The same for output.
    outputs: [u64; OUTPUTS],
}

/// A console.
pub struct Console<B> {
    bus: B,
    /// Gone after the device has failed, until it is started again.
    rings: Option<Rings>,
    /// The buffer that collects output, and how many bytes are in it.
    open: usize,
    filled: u32,
}

impl<B: Bus> Console<B> {
    /// Starts a device whose area has at least [`AREA`] bytes.
    ///
    /// # Errors
    ///
    /// The device cannot be used.
    pub fn start(mut bus: B) -> Result<Self, Problem> {
        let rings = set_up(&mut bus, Self::begin)?;
        Ok(Self {
            bus,
            rings: Some(rings),
            open: 0,
            filled: 0,
        })
    }

    fn begin(bus: &mut B) -> Result<Rings, Problem> {
        negotiate(bus, Kind::Console)?;
        bus.clear(0, AREA);
        let mut rings = Rings {
            receive: Ring::start(bus, RECEIVE.0, RECEIVE.1, true)?,
            send: Ring::start(bus, SEND.0, SEND.1, true)?,
            inputs: [0; INPUTS],
            outputs: [0; OUTPUTS],
        };
        for (at, ticket) in (INPUTS_AT..).step_by(INPUT as usize).zip(&mut rings.inputs) {
            match rings.receive.send(bus, [(at, INPUT)], INPUT) {
                Ok(made) => *ticket = made.ticket,
                // A small queue takes fewer.
                Err(_) => break,
            }
        }
        begin(bus);
        rings.receive.notify(bus);
        Ok(rings)
    }

    /// Starts the device again. What was not sent yet is lost.
    ///
    /// # Errors
    ///
    /// It cannot be used.
    pub fn restart(&mut self) -> Result<(), Problem> {
        self.rings = None;
        (self.open, self.filled) = (0, 0);
        self.rings = Some(set_up(&mut self.bus, Self::begin)?);
        Ok(())
    }

    /// Resets the device, and uses it no more until it is started again.
    pub fn stop(&mut self) {
        self.rings = None;
        (self.open, self.filled) = (0, 0);
        let _ = reset(&mut self.bus);
    }

    /// Whether the device works.
    #[must_use]
    pub const fn works(&self) -> bool {
        self.rings.is_some()
    }

    /// The device's registers and memory.
    pub const fn bus(&mut self) -> &mut B {
        &mut self.bus
    }

    /// Takes the bytes that have come in, and gives the device its buffers back.
    pub fn collect(&mut self, take: impl FnMut(u8)) {
        if self.rings.is_some() && self.take_input(take).is_none() {
            self.stop();
        }
    }

    /// `None` if the device cannot be believed any more.
    fn take_input(&mut self, mut take: impl FnMut(u8)) -> Option<()> {
        let rings = self.rings.as_mut()?;
        let mut again = false;
        // At most as many as there are buffers, so that a device cannot keep the firmware here.
        for _ in 0..INPUTS {
            let (ticket, length) = match rings.receive.receive(&mut self.bus) {
                Received::Nothing => break,
                Received::Broken => return None,
                Received::Done { ticket, length, .. } => (ticket, length),
            };
            let mut inputs = (INPUTS_AT..).step_by(INPUT as usize).zip(&mut rings.inputs);
            let (at, place) = inputs.find(|(_, own)| **own == ticket)?;
            let mut bytes = [0; INPUT as usize];
            let bytes = bytes.get_mut(..usize::try_from(length).ok()?)?;
            self.bus.get(at, bytes);
            bytes.iter().copied().for_each(&mut take);
            let made = rings.receive.send(&mut self.bus, [(at, INPUT)], INPUT);
            *place = made.ok()?.ticket;
            again = true;
        }
        if again {
            rings.receive.notify(&mut self.bus);
        }
        Some(())
    }

    /// Takes as many of these bytes as there is room for, and says how many. If it is fewer, the
    /// device has to send some first.
    pub fn write(&mut self, mut bytes: &[u8]) -> usize {
        let whole = bytes.len();
        while let Some(rings) = &self.rings
            && !bytes.is_empty()
            && rings.outputs.get(self.open) == Some(&0)
        {
            let room = OUTPUT.saturating_sub(self.filled);
            if room == 0 {
                break;
            }
            let part = u32::try_from(bytes.len()).unwrap_or(room).min(room);
            let (now, rest) = bytes.split_at(bytes.len().min(part as usize));
            let at = output_at(self.open).saturating_add(self.filled);
            self.bus.put(at, now);
            self.filled = self.filled.saturating_add(part);
            bytes = rest;
            if self.filled == OUTPUT {
                self.push();
            }
        }
        self.go_on();
        whole.saturating_sub(bytes.len())
    }

    /// Takes what the device has sent, and sends what was collected if it is idle. Says whether
    /// all is sent.
    pub fn go_on(&mut self) -> bool {
        let Some(rings) = &mut self.rings else {
            return true;
        };
        loop {
            match rings.send.receive(&mut self.bus) {
                Received::Nothing => break,
                Received::Done { ticket, .. } => {
                    let outputs = rings.outputs.iter_mut();
                    outputs
                        .filter(|own| **own == ticket)
                        .for_each(|own| *own = 0);
                }
                Received::Broken => {
                    self.stop();
                    return true;
                }
            }
        }
        if rings.outputs.iter().any(|&ticket| ticket != 0) {
            return false;
        }
        if self.filled == 0 {
            return true;
        }
        self.push();
        self.rings.is_none()
    }

    /// Gives the buffer that collects to the device, and goes on with the next.
    fn push(&mut self) {
        let Some(rings) = &mut self.rings else {
            return;
        };
        let part = (output_at(self.open), self.filled);
        match rings.send.send(&mut self.bus, [part], 0) {
            Ok(made) => {
                if let Some(place) = rings.outputs.get_mut(self.open) {
                    *place = made.ticket;
                }
                rings.send.notify(&mut self.bus);
                self.open = self.open.wrapping_add(1) % OUTPUTS;
                self.filled = 0;
            }
            // A small queue is full. This one goes when the device is done with another.
            Err(lean_boot_queue::Refusal::Full) => {}
            Err(_) => self.stop(),
        }
    }
}

/// Where a buffer for output is in the area.
fn output_at(i: usize) -> u32 {
    let i = u32::try_from(i).unwrap_or(0);
    OUTPUTS_AT.saturating_add(i.saturating_mul(OUTPUT))
}

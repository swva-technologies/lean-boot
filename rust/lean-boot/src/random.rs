// SPDX-License-Identifier: MIT
//! `EFI_RNG_PROTOCOL` (UEFI 2.11, section 37.5): bytes as the source of entropy gives them.

use lean_boot::virtio::Progress;
use lean_boot_uefi::devices::{RANDOM_RAW, Random};
use lean_boot_uefi::{Address, Guid, Status};

use crate::devices::publish;
use crate::services::serve;
use crate::state::State;
use crate::time;

/// How long the source may give nothing, in milliseconds.
const PATIENCE: u64 = 10_000;

/// Makes the protocol, and gives its address.
pub(crate) fn make(s: &mut State) -> Result<Address, Status> {
    let interface = Random {
        get_info,
        get_bytes,
    };
    publish(s, interface)
}

/// Whether this is the address of the protocol.
fn check(s: &State, this: Address) -> Result<(), Status> {
    let source = s.devices.entropy.as_ref();
    let own = source.filter(|source| source.interface == this);
    own.map(|_| ()).ok_or(Status::INVALID_PARAMETER)
}

/// `GetInfo`: the list of algorithms, which has one.
extern "efiapi" fn get_info(this: Address, size_place: Address, list: Address) -> Status {
    const SIZE: u64 = size_of::<Guid>() as u64;
    serve(|s| {
        check(s, this)?;
        let room: u64 = s.reach.load(size_place)?;
        s.reach.can_store::<u64>(size_place)?;
        if room < SIZE {
            s.reach.store(size_place, SIZE)?;
            return Err(Status::BUFFER_TOO_SMALL);
        }
        s.reach.store(list, RANDOM_RAW)?;
        s.reach.store(size_place, SIZE)
    })
}

/// `GetRNG`. An address of 0 for the algorithm leaves the choice to the firmware.
extern "efiapi" fn get_bytes(
    this: Address,
    algorithm: Address,
    length: u64,
    value: Address,
) -> Status {
    serve(|s| {
        check(s, this)?;
        if length == 0 {
            return Err(Status::INVALID_PARAMETER);
        }
        if algorithm != 0 && s.reach.load::<Guid>(algorithm)? != RANDOM_RAW {
            return Err(Status::UNSUPPORTED);
        }
        let State {
            reach,
            events,
            clock,
            devices,
            ..
        } = s;
        let out = reach.bytes_mut(value, length)?;
        let (mut done, mut seen) = (0, 0);
        let mut end = clock.after(PATIENCE);
        loop {
            let source = devices.entropy.as_mut().ok_or(Status::DEVICE_ERROR)?;
            let driver = &mut source.driver;
            // One that has failed before gets another chance.
            driver.restart().map_err(|_| Status::DEVICE_ERROR)?;
            let progress = driver.fill(out, &mut done);
            if done != seen {
                (end, seen) = (clock.after(PATIENCE), done);
            }
            let failed = match progress {
                Progress::Done => return Ok(()),
                Progress::Failed => true,
                Progress::Waiting => !time::nap(events, clock, devices, end),
            };
            if failed {
                if let Some(source) = &mut devices.entropy {
                    source.driver.stop();
                }
                // Nobody is to take what is there for the whole.
                out.fill(0);
                return Err(Status::DEVICE_ERROR);
            }
        }
    })
}

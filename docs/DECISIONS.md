<!-- SPDX-License-Identifier: MIT -->
# Decisions

"Maintainer" marks what the maintainer decided in the brief of 24 December 2026.
"Default" marks a technical choice made while planning; the maintainer can change any of
them by saying so. Numbers are never reused.

| ID | Decision | By |
|----|----------|----|
| D1 | The firmware runs in the guest at EL1, never in Odo's monitor | Maintainer |
| D2 | Cores are written in Lean 4.28.0, compiled to C and linked into Rust, without Lean's runtime | Maintainer |
| D3 | No third-party code. Cada and Lean-gz may be used, each pinned to one commit and named in the dependency gate. None is used yet | Maintainer |
| D4 | MIT license. The repository was created with the text of GPL-3.0, which this replaces | Maintainer |
| D5 | UEFI 2.11 reduced to EBBR 2.4.0, with two known gaps: optical images, and the network protocol. So EBBR's conformance profile is not claimed | Maintainer; the last point is a default |
| D6 | One script, `scripts/check.sh`, is everything CI runs | Default |
| D7 | Every loop of a core goes through one shared function that counts its rounds | Default |
| D8 | Memory a program allocates as code may be writable and executable; no other memory may | Maintainer |
| D9 | A partition table with one bad or overlapping partition is refused whole | Default |
| D10 | A wrong map key stops `ExitBootServices` before any notification function runs | Default |
| D11 | Variables live in a 64 KiB store until step 8 measures what shim and GRUB need | Default |
| D12 | With nothing to boot, the firmware says so and powers the guest off | Default |
| D13 | Block writes from a program are passed on. The firmware itself writes nothing to a disk | Default |

## D2 — How a core is linked

The method is Cada's D11 and Odo's D2. A core's state is 64-bit words the caller owns. A
load and a store of one line each connect Lean to memory, and both take a proof that the
address is inside. The build links each core by itself, which fails if it needs anything
else, and an audit reads the form Lean turns into C and refuses any allocation or
reference count.

## D7 — How "a limited amount of work" is stated

Lean proves that a function stops, not how long it takes. Cada bounds the steps of its
specifications and still owes a bound on the running code. Here every loop of a core is
one function, given a largest number of rounds and the step to repeat, and inlined by the
compiler. A second function counts the rounds that the same step makes, and the promise
`Core.Promise.bounded` is about that count. An audit refuses a core that recurses in any
other way, so no loop escapes the count.

## D8 — Memory that a program allocates

Decided by the maintainer on 24 December 2026: choice A.

The brief says that a section is never both writable and executable. That covers programs
the firmware loads. It does not cover memory that a program asks for and fills with code
itself, and two programs in every boot chain do that. shim allocates memory, copies GRUB
into it and jumps there. GRUB carries its modules, which are code, in a section that is not
executable, and links them into memory it allocates.

| Choice | Effect |
|---|---|
| **A. Code memory only** (chosen) | Memory a program allocates as `EfiLoaderCode` or `EfiBootServicesCode` is writable and executable. All other memory is not executable. The firmware's own pages, and programs it loads, keep the strict rule |
| B. All memory programs allocate | Also covers old boot loaders that put code in data memory. Nearly all RAM is then executable |
| C. None | Strictest. A program would need `EFI_MEMORY_ATTRIBUTE_PROTOCOL` to run code it loaded. Ubuntu's report says some arm64 shims crash when that protocol is there |

The choice becomes code in step 4. Whether
all three distributions work with A is known only in step 8.

## Open points that need no answer now

- **HII protocols.** EBBR requires the HII database and string protocols, for the UEFI shell
  and for compliance tests. The brief asks for whatever EBBR requires, so step 7 builds them.
  They would be the largest interface that no boot path we know of uses, so leaving them out
  as a third known gap would make the firmware smaller.
- **Which clock Odo gives a guest** (gap G6 of the platform contract).

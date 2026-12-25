-- SPDX-License-Identifier: MIT
import LeanBoot.Core.Rows

/-!
# The virtio queue, driver side: the code that runs

What the driver remembers and what a call answers are in the caller's words, which no backend
can reach:

| Word | Holds |
|---|---|
| 0 | the status: 0 done, 1 nothing new, 2 refused, 3 full, 4 broken |
| 1 | the number of the request that was made or completed |
| 2 | the slot of that request |
| 3 | the number of the next request |
| 4 | how many completions were accepted, modulo 2^16 |
| 5 | how many requests were made, modulo 2^16: the new index of the available ring |
| 6, 7 | the start and the end of the pool |
| 8 | 1 if the backend has broken the rules |
| 9 | how many descriptors the queue has, or 0 if it cannot be used |
| 10 | how many slots there are |
| 11 | where in the used ring the next completion will be |
| 12 | where in the available ring the new request goes |
| 13 | how many bytes the device says it wrote |
| 14 | what a search found: a slot, plus 1, or 0 |
| 16 to 21 | the words of the new request's three descriptors |
| 32 on | the slots, 8 words each: the request's number or 0, how many bytes the device may write, and the address and the length of each buffer, 0 where there is none |

`LeanBoot.Refinement.Virtqueue` proves that this answers what `LeanBoot.Spec.Virtqueue` says.
-/

namespace LeanBoot.Core.Virtqueue

variable {w : UInt64}

open Mem (word put)
open Rows

/-- The size of the queue, for a device that has so many descriptors. -/
def sizeFor (offered : UInt64) : UInt64 :=
  if 64 ≤ offered then 64 else if 32 ≤ offered then 32 else if 16 ≤ offered then 16
  else if 8 ≤ offered then 8 else if 4 ≤ offered then 4 else 0

/-- Empties slots. -/
def clear (m : Mem w) : Mem w :=
  loop (word m 10) 0 m fun x m =>
    if h : x * 2 < slots w then .again (x + 1) (write m (x * 2) 0 0 0 0 h) else .stop m

/-- Starts a queue in words that may hold anything. -/
@[export lean_boot_queue_start]
def start (w offered first length : UInt64) (m : Mem w) : Mem w :=
  let size := if length ≤ 18446744073709551615 - first then sizeFor offered else 0
  let first := if size = 0 then 0 else first
  let length := if size = 0 then 0 else length
  let count := if size / 3 ≤ slots w / 2 then size / 3 else slots w / 2
  let m := put (put (put (put m 3 1) 4 0) 5 0) 6 first
  let m := put (put (put (put m 7 (first + length)) 8 0) 9 size) 10 count
  clear (put (put m 11 0) 0 (if size = 0 then 2 else 0))

/-- Whether a buffer may be given to the device. -/
@[inline] def inPool (m : @& Mem w) (a l : UInt64) : Bool :=
  l != 0 && word m 6 ≤ a && a ≤ word m 7 && l ≤ word m 7 - a && l ≤ 4294967295

/-- Whether a request can be made of the first `n` buffers. The lengths of the others are 0. -/
def allowed (m : @& Mem w) (n a0 l0 a1 l1 a2 l2 writable : UInt64) : Bool :=
  1 ≤ n && n ≤ 3 && inPool m a0 l0 && (n < 2 || inPool m a1 l1) && (n < 3 || inPool m a2 l2) &&
    l0 + l1 + l2 ≤ 4294967295 &&
    (writable == 0 || writable == l2 || writable == l1 + l2 || writable == l0 + l1 + l2)

/-- Leaves in word 14 the first free slot, plus 1, or 0. -/
def search (m : Mem w) : Mem w :=
  loop (word m 10) 0 (put m 14 0) fun x m =>
    if h : x * 2 < slots w then
      if part m (x * 2) 0 h = 0 then .stop (put m 14 (x + 1)) else .again (x + 1) m
    else .stop m

/-- The second word of a descriptor, whose buffer and those after it have `rest` bytes. The
next one is `next`, or 0 if there is none. -/
@[inline] def second (l rest writable next : UInt64) : UInt64 :=
  l + 4294967296 * ((if next = 0 then 0 else 1) + if rest ≤ writable then 2 else 0) +
    281474976710656 * next

/-- Says what the descriptors of a slot hold. -/
def describe (m : Mem w) (slot n a0 l0 a1 l1 a2 l2 writable : UInt64) : Mem w :=
  let m := put (put m 16 a0) 17
    (second l0 (l0 + l1 + l2) writable (if n < 2 then 0 else slot * 3 + 1))
  let m := put (put m 18 a1) 19
    (if n < 2 then 0 else second l1 (l1 + l2) writable (if n < 3 then 0 else slot * 3 + 2))
  put (put m 20 a2) 21 (if n < 3 then 0 else second l2 l2 writable 0)

/-- Records a request in a slot, and says what to store in the rings. -/
def place (m : Mem w) (slot n a0 l0 a1 l1 a2 l2 writable : UInt64) (h : slot * 2 < slots w)
    (h' : slot * 2 + 1 < slots w) : Mem w :=
  let ticket := word m 3
  let made := word m 5
  let size := word m 9
  let m := write (write m (slot * 2) ticket writable a0 l0 h) (slot * 2 + 1) a1 l1 a2 l2 h'
  let m := describe m slot n a0 l0 a1 l1 a2 l2 writable
  let m := put (put (put m 1 ticket) 2 slot) 3 (ticket + 1)
  put (put (put m 5 ((made + 1) % 65536)) 12 (made % size)) 0 0

/-- Makes a request of `n` buffers. The device may write to the last `writable` bytes. -/
@[export lean_boot_queue_submit]
def submit (w n a0 l0 a1 l1 a2 l2 writable : UInt64) (m : Mem w) : Mem w :=
  let a1 := if n < 2 then 0 else a1
  let l1 := if n < 2 then 0 else l1
  let a2 := if n < 3 then 0 else a2
  let l2 := if n < 3 then 0 else l2
  if word m 8 = 0 then
    if allowed m n a0 l0 a1 l1 a2 l2 writable then
      let m := search m
      let slot := word m 14 - 1
      if h : word m 14 ≠ 0 ∧ word m 3 ≠ 18446744073709551615 ∧ slot * 2 < slots w ∧
          slot * 2 + 1 < slots w then
        place m slot n a0 l0 a1 l1 a2 l2 writable h.2.2.1 h.2.2.2
      else put m 0 3
    else put m 0 2
  else put m 0 4

/-- Stops believing the backend. -/
def distrust (m : Mem w) : Mem w := put (put m 8 1) 0 4

/-- Takes what the backend wrote: the index of the used ring, and the descriptor and the length
of the entry at the place in word 11. -/
@[export lean_boot_queue_receive]
def receive (w index descriptor length : UInt64) (m : Mem w) : Mem w :=
  if word m 8 = 0 then
    if index = word m 4 then put m 0 1
    else
      let slot := descriptor / 3
      if h : descriptor % 3 = 0 ∧ slot < word m 10 ∧ slot * 2 < slots w then
        let ticket := part m (slot * 2) 0 h.2.2
        if ticket ≠ 0 ∧ length ≤ part m (slot * 2) 1 h.2.2 then
          let seen := (word m 4 + 1) % 65536
          let m := setPart m (slot * 2) 0 0 h.2.2
          let m := put (put (put m 1 ticket) 2 slot) 13 length
          let place := seen % word m 9
          put (put (put m 4 seen) 11 place) 0 0
        else distrust m
      else distrust m
  else put m 0 4

end LeanBoot.Core.Virtqueue

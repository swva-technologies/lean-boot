-- SPDX-License-Identifier: MIT
import LeanBoot.Authenticode.Theorems
import LeanBoot.BootOrder.Theorems
import LeanBoot.Clock.Refinement
import LeanBoot.DeviceTree.Theorems
import LeanBoot.Devices.Theorems
import LeanBoot.Fat.Theorems
import LeanBoot.Handles.Theorems
import LeanBoot.HashList.Theorems
import LeanBoot.Hii.Theorems
import LeanBoot.LoadOption.Theorems
import LeanBoot.Loader.Theorems
import LeanBoot.Mapping.Theorems
import LeanBoot.MemoryMap.Theorems
import LeanBoot.Names.Refinement
import LeanBoot.Partition.Theorems
import LeanBoot.SavedVariables.Theorems
import LeanBoot.Sha256.Theorems
import LeanBoot.SignedList.Theorems
import LeanBoot.SlhDsa.Refinement
import LeanBoot.SmallBlocks.Theorems
import LeanBoot.Variables.Theorems
import LeanBoot.Virtqueue.Theorems

/-!
# The promises that are kept

One theorem for each list of promises in `LeanBoot.Promises.Spec` that has been proved
of the core that runs. A list appears here whole or not at all. The audit in
`LeanBootAudit.Audit` counts them, and names those still open.
-/

namespace LeanBootAudit

open LeanBoot LeanBoot.Core.DeviceTree LeanBoot.Core.MemoryMap

/-- The linked call that reads a device tree. Its input is the bytes of the tree and
whatever the words for its answer held before. -/
theorem tree_reader_core : reader.Promise := reader_kept

/-- The linked call that gives the size of a device tree from its first eight bytes. -/
theorem tree_size_core : sized.Promise := sized_kept

/-- What the reader's answers may be used for. `values_inside` holds because the reader
hands out no range of a property's value: it decodes each one itself. -/
theorem tree_reader_safe : DeviceTree.Promise find := find_kept

/-- The linked calls that set up the memory map, after any such calls before them. -/
theorem memory_setup_core : preparer.Promise := preparer_kept

/-- The five linked calls that programs reach, after any calls before them. -/
theorem memory_calls_core : caller.Promise := caller_kept

/-- The linked call that shows an entry of the map, after any calls. -/
theorem memory_entry_core : shower.Promise := shower_kept

/-- The two linked calls that say whether a call is for the map or for a region of small blocks. -/
theorem small_blocks_core : Core.SmallBlocks.router.Promise := Core.SmallBlocks.router_kept

/-- The memory services: the linked calls of the map, in the words the firmware has, and with them
the regions of small blocks. A region does what Cada's specification of its heap says, and
`Core.SmallBlocks.started`, `gives` and `takes_back` say that of Cada's linked calls. -/
theorem memory_services_safe : MemoryMap.Promise (Core.SmallBlocks.services Sizes.firmware) :=
  Core.SmallBlocks.services_kept _

/-- The linked call that starts the table of handles, whatever its words held. -/
theorem handles_start_core : Core.Handles.starter.Promise := Core.Handles.starter_kept

/-- The five linked calls that use the table of handles, after any calls before them. -/
theorem handles_calls_core : Core.Handles.caller.Promise := Core.Handles.caller_kept

/-- Handles and protocols, as the linked calls keep them in the words the firmware has. -/
theorem handles_safe : Handles.Promise (Core.Handles.table Core.Handles.Sizes.firmware) :=
  Core.Handles.table_kept _

/-- The linked call that reads a program's headers and sections. -/
theorem loader_open_core : Core.Loader.opener.Promise := Core.Loader.opener_kept

/-- The linked call that finds the next word to relocate, after any such calls. -/
theorem loader_next_core : Core.Loader.goer.Promise := Core.Loader.goer_kept

/-- What the firmware does to load a program, whatever is in the file. What the words for the
answer held does not matter, by `Core.Loader.plan_same`. -/
theorem loader_safe : Loader.Promise (Core.Loader.plan Core.Loader.Room.firmware) :=
  Core.Loader.plan_kept _

/-- The linked call that starts the page tables, whatever its words held. -/
theorem mapping_start_core : Core.Mapping.starter.Promise := Core.Mapping.starter_kept

/-- The eight linked calls that change the page tables or look at them, after any calls before
them. -/
theorem mapping_calls_core : Core.Mapping.caller.Promise := Core.Mapping.caller_kept

/-- The page tables, as the linked calls keep them in the words the firmware has. -/
theorem mapping_safe : Mapping.Promise (Core.Mapping.tables Core.Mapping.Sizes.firmware) :=
  Core.Mapping.tables_kept _

/-- The linked call that starts a virtio queue, whatever its words held. -/
theorem queue_start_core : Core.Virtqueue.starter.Promise := Core.Virtqueue.starter_kept

/-- The two linked calls that use a virtio queue, after any calls before them and whatever the
device wrote. -/
theorem queue_calls_core : Core.Virtqueue.caller.Promise := Core.Virtqueue.caller_kept

/-- The driver's side of a virtio queue, as the linked calls keep it in the words the firmware
has. -/
theorem queue_safe : Virtqueue.Promise (Core.Virtqueue.queue Core.Virtqueue.Sizes.firmware) :=
  Core.Virtqueue.queue_kept _

/-- The fourteen linked calls that judge what a device or a terminal says. -/
theorem devices_core : Core.Devices.caller.Promise := Core.Devices.caller_kept

/-- What the firmware believes of a device, as the linked calls decide it. -/
theorem devices_safe : Devices.Promise Core.Devices.rules := Core.Devices.rules_kept

/-- The linked call that goes on with a checksum, whatever it was. -/
theorem crc32_core : Core.Crc32.updater.Promise := Core.Crc32.updater_kept

/-- The linked call that starts a hash. -/
theorem sha256_start_core : Core.Sha256.starter.Promise := Core.Sha256.starter_kept

/-- The linked call that goes on with a hash, wherever the message was cut. -/
theorem sha256_update_core : Core.Sha256.adder.Promise := Core.Sha256.adder_kept

/-- The linked call that ends a hash. -/
theorem sha256_finish_core : Core.Sha256.ender.Promise := Core.Sha256.ender_kept

/-- The linked call that says which bytes of a program are hashed. -/
theorem authenticode_core : Core.Authenticode.divider.Promise := Core.Authenticode.divider_kept

/-- The linked call that says whether a list has a hash. -/
theorem hash_list_core : Core.HashList.asker.Promise := Core.HashList.asker_kept

/-- The checks before a program is loaded, by those two calls. `Core.Authenticode.hash_right` says that the
pieces which the firmware hashes make up the message, and `Core.Authenticode.loads_same` that two files with one
message are loaded alike. `Core.HashList.checks_kept` says it whatever the words held. -/
theorem secure_boot_safe : SecureBoot.Promise (Core.Authenticode.prepare 32 (by decide) fun _ => 0)
    (Core.HashList.look 32 (by decide) fun _ => 0) :=
  Core.HashList.checks_kept _ _ _

/-- The linked call that checks a signature, by FIPS 205 for SLH-DSA-SHA2-128s. Its input is the bytes of the
signature with those of the message after them, and the words, with the key in the first four. -/
theorem signature_core : Core.SlhDsa.verifier.Promise := Core.SlhDsa.verifier_kept

/-- The linked call that looks at what surrounds the list in a signed file. -/
theorem signed_list_core : Core.SignedList.fitter.Promise := Core.SignedList.fitter_kept

/-- Whether a program may start, as the firmware finds out with that call, the one for signatures and the one
that looks in a list. -/
theorem decision_safe : SecureBoot.DecisionPromise Spec.SlhDsa.verify Core.SignedList.allows :=
  Core.SignedList.allows_kept

/-- The linked call that gives the size of a GPT header. -/
theorem gpt_size_core : Core.Partition.sizer.Promise := Core.Partition.sizer_kept

/-- The linked call that reads a GPT header. -/
theorem gpt_header_core : Core.Partition.headers.Promise := Core.Partition.headers_kept

/-- The linked call that reads the entries of a GPT, after the one for its header. -/
theorem gpt_entries_core : Core.Partition.lister.Promise := Core.Partition.lister_kept

/-- The linked call that reads a classic MBR. -/
theorem mbr_core : Core.Partition.classics.Promise := Core.Partition.classics_kept

/-- What the firmware makes of a disk, whatever it holds. What the words for the answers held
does not matter, by `Core.Partition.reading_same`. -/
theorem partitions_safe : Partition.Promise (Core.Partition.reading Core.Partition.Room.firmware) :=
  Core.Partition.reading_kept _

/-- The linked call that reads the first sector of a FAT volume. -/
theorem fat_open_core : Core.Fat.opener.Promise := Core.Fat.opener_kept

/-- The linked calls that say what to read of a file or a directory, one after the other. -/
theorem fat_follow_core : Core.Fat.follower.Promise := Core.Fat.follower_kept

/-- Reading a part of a file, whatever the volume holds. `Core.Fat.reading_kept` says it whatever
the words held and whichever files were read before, and `Core.Fat.resuming_did` of a read that
goes on from a place that an earlier one reached. -/
theorem files_safe : Fat.FilePromise (Core.Fat.reading Core.Fat.Room.firmware) :=
  Core.Fat.reading_kept _

/-- Reading a directory in the same way. -/
theorem directories_safe : Fat.DirectoryPromise (Core.Fat.directory Core.Fat.Room.firmware)
    (Core.Fat.root Core.Fat.Room.firmware) :=
  Core.Fat.directory_kept _

/-- The linked call that finds the next entry of a directory. -/
theorem names_next_core : Core.Names.finder.Promise := Core.Names.finder_kept

/-- The linked call that compares a name with that entry's two. -/
theorem names_same_core : Core.Names.comparer.Promise := Core.Names.comparer_kept

/-- The linked call that starts the store of variables, whatever its words held. -/
theorem variables_start_core : Core.Variables.starter.Promise := Core.Variables.starter_kept

/-- The four linked calls that use the store, after any calls before them. -/
theorem variables_calls_core : Core.Variables.caller.Promise := Core.Variables.caller_kept

/-- The variables, as the linked calls keep them in the words the firmware has. -/
theorem variables_safe : Variables.Promise (Core.Variables.table Core.Variables.Sizes.firmware) :=
  Core.Variables.table_kept _

/-- The linked call that says what the start of a disk is. -/
theorem saved_kind_core : Core.SavedVariables.kinder.Promise := Core.SavedVariables.kinder_kept

/-- The linked call that makes a copy of what a store holds, after any calls to the store. -/
theorem saved_stamp_core : Core.SavedVariables.stamper.Promise := Core.SavedVariables.stamper_kept

/-- The linked call that says whether a copy is good, whatever it holds. -/
theorem saved_check_core : Core.SavedVariables.checker.Promise := Core.SavedVariables.checker_kept

/-- The linked call that says which of two copies is newer. -/
theorem saved_newer_core : Core.SavedVariables.comparer.Promise := Core.SavedVariables.comparer_kept

/-- The linked call that finds the next variable that is kept on a disk. -/
theorem saved_next_core : Core.SavedVariables.nexter.Promise := Core.SavedVariables.nexter_kept

/-- Variables over a restart: what the firmware makes of a disk and what it writes there, with those calls and the
ones of the store, in the words that it has. -/
theorem saved_variables_safe :
    SavedVariables.Promise (Core.SavedVariables.keeper Core.Variables.Sizes.firmware false) :=
  Core.SavedVariables.keeper_kept _ (by decide) false

/-- The same without Secure Boot. Then a disk also keeps variables that only programs before the operating system
can read. -/
theorem saved_variables_all_safe :
    SavedVariables.Promise (Core.SavedVariables.keeper Core.Variables.Sizes.firmware true) :=
  Core.SavedVariables.keeper_kept _ (by decide) true

/-- The linked call that says what to try next, whatever the two variables hold. -/
theorem boot_attempt_core : Core.BootOrder.chooser.Promise := Core.BootOrder.chooser_kept

/-- Choosing what to boot, as the firmware does it with that call. -/
theorem boot_order_safe : BootOrder.Promise Core.BootOrder.choose := Core.BootOrder.choose_kept

/-- The linked call that reads a load option. -/
theorem load_option_core : Core.LoadOption.reader.Promise := Core.LoadOption.reader_kept

/-- What the firmware makes of a load option, whatever it holds. -/
theorem load_option_safe : LoadOption.Promise Core.LoadOption.find := Core.LoadOption.find_kept

/-- The linked call that gives the date of what a clock says. -/
theorem clock_date_core : Core.Clock.reader.Promise := Core.Clock.reader_kept

/-- The linked call that gives what to set a clock to. That and the date go together, by
`Spec.Clock.count_date` and `Spec.Clock.date_right`. -/
theorem clock_count_core : Core.Clock.counter.Promise := Core.Clock.counter_kept

/-- The eight linked calls that read a list of packages, or one package. -/
theorem packages_core : Core.Hii.caller.Promise := Core.Hii.caller_kept

/-- The linked call that finds a string, however many numbers stand for one another. -/
theorem packages_string_core : Core.Hii.follower.Promise := Core.Hii.follower_kept

/-- What the firmware makes of lists and packages, whatever is in them. -/
theorem packages_safe : Hii.Promise Core.Hii.packages := Core.Hii.packages_kept

end LeanBootAudit

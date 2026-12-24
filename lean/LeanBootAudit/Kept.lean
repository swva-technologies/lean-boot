-- SPDX-License-Identifier: MIT
import LeanBoot

/-!
# The promises that are kept

One theorem for each list of promises in `LeanBoot.Promises` that has been proved
of the core that runs. A list appears here whole or not at all. The audit in
`LeanBootAudit.Audit` counts them, and names those still open.
-/

namespace LeanBootAudit

open LeanBoot LeanBoot.Core.DeviceTree

/-- The linked call that reads a device tree. Its input is the bytes of the tree and
whatever the words for its answer held before. -/
theorem tree_reader_core : reader.Promise := reader_kept

/-- The linked call that gives the size of a device tree from its first eight bytes. -/
theorem tree_size_core : sized.Promise := sized_kept

/-- What the reader's answers may be used for. `values_inside` holds because the reader
hands out no range of a property's value: it decodes each one itself. -/
theorem tree_reader_safe : DeviceTree.Promise find := find_kept

end LeanBootAudit

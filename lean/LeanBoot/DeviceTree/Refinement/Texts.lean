-- SPDX-License-Identifier: MIT
import LeanBoot.Text.Refinement

/-!
# Device tree reader: its texts

One theorem for each text the core compares with: the bytes it tests one by one are the
text that the specification names.
-/

namespace LeanBoot.Core.DeviceTree

open LeanBoot.Spec.DeviceTree

variable {n : UInt64} (t : Input n) (p len : UInt64) (h : p.toNat + 32 < 2 ^ 64)

/-- The bytes that a start and a length give. -/
abbrev span (p len : UInt64) : Span := ⟨p.toNat, len.toNat⟩

include h

theorem begins_address_cells :
    (begins% t p len "#address-cells") =
      begins t.view (span p len) "#address-cells" := by
  same_begins "#address-cells"

theorem begins_size_cells :
    (begins% t p len "#size-cells") =
      begins t.view (span p len) "#size-cells" := by
  same_begins "#size-cells"

theorem begins_compatible :
    (begins% t p len "compatible") =
      begins t.view (span p len) "compatible" := by
  same_begins "compatible"

theorem begins_status :
    (begins% t p len "status") =
      begins t.view (span p len) "status" := by
  same_begins "status"

theorem begins_reg :
    (begins% t p len "reg") =
      begins t.view (span p len) "reg" := by
  same_begins "reg"

theorem begins_device_type :
    (begins% t p len "device_type") =
      begins t.view (span p len) "device_type" := by
  same_begins "device_type"

theorem begins_interrupts :
    (begins% t p len "interrupts") =
      begins t.view (span p len) "interrupts" := by
  same_begins "interrupts"

theorem begins_method :
    (begins% t p len "method") =
      begins t.view (span p len) "method" := by
  same_begins "method"

theorem begins_memory_region :
    (begins% t p len "memory-region") =
      begins t.view (span p len) "memory-region" := by
  same_begins "memory-region"

theorem begins_phandle :
    (begins% t p len "phandle") =
      begins t.view (span p len) "phandle" := by
  same_begins "phandle"

theorem begins_no_map :
    (begins% t p len "no-map") =
      begins t.view (span p len) "no-map" := by
  same_begins "no-map"

theorem begins_dma_ranges :
    (begins% t p len "dma-ranges") =
      begins t.view (span p len) "dma-ranges" := by
  same_begins "dma-ranges"

theorem begins_interconnects :
    (begins% t p len "interconnects") =
      begins t.view (span p len) "interconnects" := by
  same_begins "interconnects"

theorem begins_interconnect_names :
    (begins% t p len "interconnect-names") =
      begins t.view (span p len) "interconnect-names" := by
  same_begins "interconnect-names"

theorem begins_dma_mem :
    (begins% t p len "dma-mem") =
      begins t.view (span p len) "dma-mem" := by
  same_begins "dma-mem"

theorem begins_virtio_mmio :
    (begins% t p len "virtio,mmio") =
      begins t.view (span p len) "virtio,mmio" := by
  same_begins "virtio,mmio"

theorem begins_arm_pl011 :
    (begins% t p len "arm,pl011") =
      begins t.view (span p len) "arm,pl011" := by
  same_begins "arm,pl011"

theorem begins_arm_pl031 :
    (begins% t p len "arm,pl031") =
      begins t.view (span p len) "arm,pl031" := by
  same_begins "arm,pl031"

theorem begins_arm_psci_1_0 :
    (begins% t p len "arm,psci-1.0") =
      begins t.view (span p len) "arm,psci-1.0" := by
  same_begins "arm,psci-1.0"

theorem begins_arm_armv8_timer :
    (begins% t p len "arm,armv8-timer") =
      begins t.view (span p len) "arm,armv8-timer" := by
  same_begins "arm,armv8-timer"

theorem begins_arm_cortex_a15_gic :
    (begins% t p len "arm,cortex-a15-gic") =
      begins t.view (span p len) "arm,cortex-a15-gic" := by
  same_begins "arm,cortex-a15-gic"

theorem begins_arm_gic_400 :
    (begins% t p len "arm,gic-400") =
      begins t.view (span p len) "arm,gic-400" := by
  same_begins "arm,gic-400"

theorem begins_restricted_dma_pool :
    (begins% t p len "restricted-dma-pool") =
      begins t.view (span p len) "restricted-dma-pool" := by
  same_begins "restricted-dma-pool"

theorem is_okay :
    (is% t p len "okay") =
      is t.view (span p len) "okay" := by
  same_is "okay"

theorem is_ok :
    (is% t p len "ok") =
      is t.view (span p len) "ok" := by
  same_is "ok"

theorem is_memory :
    (is% t p len "memory") =
      is t.view (span p len) "memory" := by
  same_is "memory"

theorem is_hvc :
    (is% t p len "hvc") =
      is t.view (span p len) "hvc" := by
  same_is "hvc"

theorem is_smc :
    (is% t p len "smc") =
      is t.view (span p len) "smc" := by
  same_is "smc"

theorem is_reserved :
    (is% t p len "reserved") =
      is t.view (span p len) "reserved" := by
  same_is "reserved"

theorem is_reserved_memory :
    (is% t p len "reserved-memory") =
      is t.view (span p len) "reserved-memory" := by
  same_is "reserved-memory"

end LeanBoot.Core.DeviceTree

module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard4.Part1

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJKernelIV LJMod36AtomicCert LJMod36Spectral LJMod36Operators
namespace LJBoxCerts

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_0 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (7) (176/25)) 6 = true := by
  decide +kernel

-- Split at the rational midpoint so each half is checked independently.
theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_1 :
    checkHalfCellOnce collapsedBox 16 7 (14/10000) (intervalBox (176/25) (707/100)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_2 :
    checkHalfCellOnce collapsedBox 16 7 (14/10000) (intervalBox (707/100) (71/10)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_3 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (71/10) (179/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_4 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (179/25) (361/50)) 6 = true := by
  decide +kernel


end LJBoxCerts

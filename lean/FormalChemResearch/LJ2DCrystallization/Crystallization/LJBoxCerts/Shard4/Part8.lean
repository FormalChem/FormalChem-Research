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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_30 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (218/25) (439/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_31 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (439/50) (221/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_32 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (221/25) (89/10)) 6 = true := by
  decide +kernel

-- Split at the rational midpoint so each half is checked independently.
theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_33 :
    checkHalfCellOnce collapsedBox 16 9 (14/10000) (intervalBox (89/10) (893/100)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_34 :
    checkHalfCellOnce collapsedBox 16 9 (14/10000) (intervalBox (893/100) (224/25)) 6 = true := by
  decide +kernel


end LJBoxCerts

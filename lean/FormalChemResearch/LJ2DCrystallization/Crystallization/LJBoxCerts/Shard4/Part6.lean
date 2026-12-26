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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_20 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (203/25) (409/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_21 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (409/50) (206/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_22 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (206/25) (83/10)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_23 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (83/10) (209/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_24 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (209/25) (421/50)) 6 = true := by
  decide +kernel


end LJBoxCerts

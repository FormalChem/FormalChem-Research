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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_10 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (188/25) (379/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_11 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (379/50) (191/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_12 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (191/25) (77/10)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_13 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (77/10) (194/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_14 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (194/25) (391/50)) 6 = true := by
  decide +kernel


end LJBoxCerts

module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard5.Part1

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJKernelIV LJMod36AtomicCert LJMod36Spectral LJMod36Operators
namespace LJBoxCerts

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_10 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (1429/150) (767/80)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_11 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (767/80) (5789/600)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_12 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (5789/600) (11651/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_13 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (11651/1200) (977/100)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_14 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (977/100) (11797/1200)) 6 = true := by
  decide +kernel


end LJBoxCerts

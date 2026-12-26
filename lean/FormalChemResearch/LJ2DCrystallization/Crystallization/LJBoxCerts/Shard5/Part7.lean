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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_25 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (12527/1200) (21/2)) 6 = true := by
  decide +kernel

-- Node 12, [21/2, 12].
theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_26 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (21/2) (12673/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_27 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (12673/1200) (6373/600)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_28 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (6373/600) (4273/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_29 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (4273/400) (3223/300)) 6 = true := by
  decide +kernel


end LJBoxCerts

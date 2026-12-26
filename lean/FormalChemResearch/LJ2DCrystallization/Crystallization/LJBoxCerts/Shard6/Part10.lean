module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard6.Part1

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJKernelIV LJMod36AtomicCert LJMod36Spectral LJMod36Operators
namespace LJBoxCerts

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_40 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (4277/300) (5727/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_41 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5727/400) (8627/600)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_42 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (8627/600) (17327/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_43 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (17327/1200) (29/2)) 6 = true := by
  decide +kernel


end LJBoxCerts

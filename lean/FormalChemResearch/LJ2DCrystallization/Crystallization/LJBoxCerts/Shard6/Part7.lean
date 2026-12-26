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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_25 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16013/1200) (2681/200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_26 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2681/200) (16159/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_27 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16159/1200) (2029/150)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_28 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2029/150) (1087/80)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_29 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1087/80) (8189/600)) 6 = true := by
  decide +kernel


end LJBoxCerts

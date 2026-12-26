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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_30 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (8189/600) (16451/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_31 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16451/1200) (1377/100)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_32 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1377/100) (16597/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_33 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16597/1200) (1667/120)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_34 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1667/120) (5581/400)) 6 = true := by
  decide +kernel


end LJBoxCerts

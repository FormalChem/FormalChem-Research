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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_5 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (1227/100) (4931/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_6 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (4931/400) (2477/200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_7 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (2477/200) (4977/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_8 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (4977/400) (25/2)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_9 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (25/2) (5023/400)) 6 = true := by
  decide +kernel


end LJBoxCerts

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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_0 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox 12 (301/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_1 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (301/25) (4839/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_2 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (4839/400) (2431/200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_3 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (2431/200) (977/80)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_4 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (977/80) (1227/100)) 6 = true := by
  decide +kernel


end LJBoxCerts

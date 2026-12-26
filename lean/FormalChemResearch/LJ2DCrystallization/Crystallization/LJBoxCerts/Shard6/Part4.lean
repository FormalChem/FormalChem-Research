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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_10 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5023/400) (2523/200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_11 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2523/200) (5069/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_12 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5069/400) (1273/100)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_13 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1273/100) (1023/80)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_14 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1023/80) (2569/200)) 6 = true := by
  decide +kernel


end LJBoxCerts

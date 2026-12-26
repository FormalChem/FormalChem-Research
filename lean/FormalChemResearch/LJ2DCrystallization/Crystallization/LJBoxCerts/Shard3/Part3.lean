module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard3.Part1

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJKernelIV LJMod36AtomicCert LJMod36Spectral LJMod36Operators
namespace LJBoxCerts

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_5 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1689/400) (257/60)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_6 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (257/60) (5213/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_7 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (5213/1200) (881/200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_8 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (881/200) (5359/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_9 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (5359/1200) (679/150)) 6 = true := by
  decide +kernel


end LJBoxCerts

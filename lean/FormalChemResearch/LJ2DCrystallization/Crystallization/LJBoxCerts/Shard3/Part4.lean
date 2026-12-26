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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_10 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (679/150) (367/80)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_11 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (367/80) (2789/600)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_12 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (2789/600) (5651/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_13 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (5651/1200) (477/100)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_14 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (477/100) (5797/1200)) 6 = true := by
  decide +kernel


end LJBoxCerts

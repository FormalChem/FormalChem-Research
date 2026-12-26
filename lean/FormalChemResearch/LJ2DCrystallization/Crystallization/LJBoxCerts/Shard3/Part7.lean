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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_25 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (6527/1200) (11/2)) 6 = true := by
  decide +kernel

-- Node 7, [11/2, 7].
theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_26 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (11/2) (6673/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_27 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (6673/1200) (3373/600)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_28 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (3373/600) (2273/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_29 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (2273/400) (1723/300)) 6 = true := by
  decide +kernel


end LJBoxCerts

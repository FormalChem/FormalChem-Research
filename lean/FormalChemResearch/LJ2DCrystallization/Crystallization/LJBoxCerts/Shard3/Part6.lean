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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_20 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1027/200) (1247/240)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_21 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1247/240) (1577/300)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_22 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1577/300) (2127/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_23 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (2127/400) (3227/600)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_24 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (3227/600) (6527/1200)) 6 = true := by
  decide +kernel


end LJBoxCerts

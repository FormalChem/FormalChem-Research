module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard2.Part1

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJMod36AtomicCert LJMod36Operators LJMod36Spectral
namespace LJBoxCerts

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_15 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (29/10) (293/100)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_16 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (293/100) (74/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_17 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (74/25) 3) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_18 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox 3 (76/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_19 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (76/25) (1239/400)) 6 = true := by
  decide +kernel


end LJBoxCerts

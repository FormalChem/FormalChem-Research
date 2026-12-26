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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_30 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1469/400) (373/100)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_31 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (373/100) (303/80)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_32 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (303/80) (769/200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_33 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (769/200) (1561/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_34 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1561/400) (99/25)) 6 = true := by
  decide +kernel


end LJBoxCerts

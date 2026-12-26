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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_10 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (13/5) (133/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_11 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (133/50) (68/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_12 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (68/25) (139/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_13 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (139/50) (71/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_14 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (71/25) (29/10)) 6 = true := by
  decide +kernel

-- Split [29/10, 74/25] at 293/100 to check the halves in separate kernel reductions.

end LJBoxCerts

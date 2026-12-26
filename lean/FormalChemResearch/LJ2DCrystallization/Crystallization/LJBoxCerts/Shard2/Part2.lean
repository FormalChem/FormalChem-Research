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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_0 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox 2 (103/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_1 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (103/50) (53/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_2 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (53/25) (109/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_3 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (109/50) (56/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_4 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (56/25) (23/10)) 6 = true := by
  decide +kernel


end LJBoxCerts

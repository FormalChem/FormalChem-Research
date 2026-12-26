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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_5 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (23/10) (59/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_6 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (59/25) (121/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_7 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (121/50) (62/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_8 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (62/25) (127/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_9 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (127/50) (13/5)) 6 = true := by
  decide +kernel


end LJBoxCerts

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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_20 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (1239/400) (631/200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_21 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (631/200) (257/80)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_22 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (257/80) (327/100)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_23 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (327/100) (1331/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_24 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (1331/400) (677/200)) 6 = true := by
  decide +kernel


end LJBoxCerts

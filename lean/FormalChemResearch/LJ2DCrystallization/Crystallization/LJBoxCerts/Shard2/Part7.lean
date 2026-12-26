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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_25 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (677/200) (1377/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_26 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (1377/400) (7/2)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_27 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (7/2) (1423/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_28 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1423/400) (723/200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_box_29 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (723/200) (1469/400)) 6 = true := by
  decide +kernel


end LJBoxCerts

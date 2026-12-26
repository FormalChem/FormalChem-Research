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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_40 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (3811/600) (513/80)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_41 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (513/80) (971/150)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_42 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (971/150) (7841/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_43 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (7841/1200) (1319/200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_44 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (1319/200) (7987/1200)) 6 = true := by
  decide +kernel


end LJBoxCerts

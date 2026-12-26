module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard5.Part1

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJKernelIV LJMod36AtomicCert LJMod36Spectral LJMod36Operators
namespace LJBoxCerts

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_5 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (3689/400) (557/60)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_6 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (557/60) (11213/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_7 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (11213/1200) (1881/200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_8 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (1881/200) (11359/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_9 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (11359/1200) (1429/150)) 6 = true := by
  decide +kernel


end LJBoxCerts

module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard4.Part1

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJKernelIV LJMod36AtomicCert LJMod36Spectral LJMod36Operators
namespace LJBoxCerts

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_5 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (361/50) (182/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_6 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (182/25) (367/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_7 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (367/50) (37/5)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_8 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (37/5) (373/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_9 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (373/50) (188/25)) 6 = true := by
  decide +kernel


end LJBoxCerts

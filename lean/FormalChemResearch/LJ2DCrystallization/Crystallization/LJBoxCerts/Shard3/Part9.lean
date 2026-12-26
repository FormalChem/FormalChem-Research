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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_35 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (2419/400) (733/120)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_36 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (733/120) (7403/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_37 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (7403/1200) (623/100)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_38 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (623/100) (7549/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_39 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (7549/1200) (3811/600)) 6 = true := by
  decide +kernel


end LJBoxCerts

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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_35 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (4419/400) (1333/120)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_36 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (1333/120) (13403/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_37 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (13403/1200) (1123/100)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_38 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (1123/100) (13549/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_39 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (13549/1200) (6811/600)) 6 = true := by
  decide +kernel


end LJBoxCerts

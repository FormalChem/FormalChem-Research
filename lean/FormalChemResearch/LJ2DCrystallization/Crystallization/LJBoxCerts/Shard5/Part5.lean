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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_15 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (11797/1200) (1187/120)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_16 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (1187/120) (3981/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_17 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (3981/400) (751/75)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_18 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (751/75) (12089/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_19 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (12089/1200) (2027/200)) 6 = true := by
  decide +kernel


end LJBoxCerts

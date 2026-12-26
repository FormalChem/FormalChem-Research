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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_15 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (5797/1200) (587/120)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_16 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (587/120) (1981/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_17 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1981/400) (376/75)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_18 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (376/75) (6089/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_19 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (6089/1200) (1027/200)) 6 = true := by
  decide +kernel


end LJBoxCerts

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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_15 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (391/50) (197/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_16 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (197/25) (397/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_17 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (397/50) (8)) 6 = true := by
  decide +kernel

-- Node 9, [8, 9].
theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_18 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (8) (403/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_19 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (403/50) (203/25)) 6 = true := by
  decide +kernel


end LJBoxCerts

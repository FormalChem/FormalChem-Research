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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_25 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (421/50) (212/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_26 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (212/25) (427/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_27 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (427/50) (43/5)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_28 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (43/5) (433/50)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard4_box_29 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (433/50) (218/25)) 6 = true := by
  decide +kernel


end LJBoxCerts

module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard6.Part1

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJKernelIV LJMod36AtomicCert LJMod36Spectral LJMod36Operators
namespace LJBoxCerts

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_35 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5581/400) (1051/75)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_36 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1051/75) (16889/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_37 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16889/1200) (2827/200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_38 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2827/200) (3407/240)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_39 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (3407/240) (4277/300)) 6 = true := by
  decide +kernel


end LJBoxCerts

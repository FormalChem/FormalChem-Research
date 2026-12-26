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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_30 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (1723/300) (1393/240)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_31 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (1393/240) (1173/200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_32 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (1173/200) (7111/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_33 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (7111/1200) (449/75)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_34 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (449/75) (2419/400)) 6 = true := by
  decide +kernel


end LJBoxCerts

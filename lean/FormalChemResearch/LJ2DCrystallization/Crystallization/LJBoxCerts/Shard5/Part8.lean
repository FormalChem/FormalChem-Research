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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_30 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (3223/300) (2593/240)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_31 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (2593/240) (2173/200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_32 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (2173/200) (13111/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_33 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (13111/1200) (824/75)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_34 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (824/75) (4419/400)) 6 = true := by
  decide +kernel


end LJBoxCerts

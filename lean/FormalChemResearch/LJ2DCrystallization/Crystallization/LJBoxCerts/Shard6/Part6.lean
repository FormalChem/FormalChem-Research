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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_20 :
    checkHalfCellOnce collapsedBox 16 13 (18/1000000) (intervalBox (31369/2400) (15721/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_21 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (15721/1200) (7897/600)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_22 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (7897/600) (5289/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_23 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5289/400) (797/60)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_24 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (797/60) (16013/1200)) 6 = true := by
  decide +kernel


end LJBoxCerts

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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_15 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2569/200) (5161/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_16 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5161/400) (324/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_17 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (324/25) 13) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_18 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox 13 (326/25)) 6 = true := by
  decide +kernel

-- Split [326/25, 15721/1200] at 31369/2400 for separate kernel reductions.
theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_box_19 :
    checkHalfCellOnce collapsedBox 16 13 (18/1000000) (intervalBox (326/25) (31369/2400)) 6 = true := by
  decide +kernel


end LJBoxCerts

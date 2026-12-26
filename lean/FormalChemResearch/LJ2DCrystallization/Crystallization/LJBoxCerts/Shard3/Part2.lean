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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_0 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (4) (101/25)) 6 = true := by
  decide +kernel

-- Split at the rational midpoint so each half is checked independently.
theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_1 :
    checkHalfCellOnce collapsedBox 16 4 (14/10000) (intervalBox (101/25) (9769/2400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_2 :
    checkHalfCellOnce collapsedBox 16 4 (14/10000) (intervalBox (9769/2400) (4921/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_3 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (4921/1200) (2497/600)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_4 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (2497/600) (1689/400)) 6 = true := by
  decide +kernel


end LJBoxCerts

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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_45 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (13987/1200) (703/60)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_46 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (703/60) (4711/400)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_47 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (4711/400) (7103/600)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_48 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (7103/600) (14279/1200)) 6 = true := by
  decide +kernel

-- Split at the rational midpoint so each half is checked independently.
theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_49 :
    checkHalfCellOnce collapsedBox 16 12 (14/10000) (intervalBox (14279/1200) (28631/2400)) 6 = true := by
  decide +kernel


end LJBoxCerts

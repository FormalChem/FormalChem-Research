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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_40 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (6811/600) (913/80)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_41 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (913/80) (1721/150)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_42 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (1721/150) (13841/1200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_43 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (13841/1200) (2319/200)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard5_box_44 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (2319/200) (13987/1200)) 6 = true := by
  decide +kernel


end LJBoxCerts

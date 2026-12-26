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

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_50 :
    checkHalfCellOnce collapsedBox 16 7 (14/10000) (intervalBox (16631/2400) (174/25)) 6 = true := by
  decide +kernel

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard3_box_51 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (174/25) (7)) 6 = true := by
  decide +kernel


end LJBoxCerts

module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard1.Part1

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJKernelIV LJMod36AtomicCert LJMod36Spectral LJMod36Operators
namespace LJBoxCerts

theorem box_35 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (47/25) (97/50)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_36 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (97/50) (2)) 6 = true := by
  apply ofSides <;> decide +kernel

end LJBoxCerts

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

theorem box_30 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (79/50) (41/25)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_31 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (41/25) (17/10)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_32 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (17/10) (44/25)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_33 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (44/25) (91/50)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_34 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (91/50) (47/25)) 6 = true := by
  apply ofSides <;> decide +kernel

end LJBoxCerts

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

theorem box_20 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (26/25) (107/100)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_21 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (107/100) (11/10)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_22 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (11/10) (29/25)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_23 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (29/25) (61/50)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_24 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (61/50) (32/25)) 6 = true := by
  apply ofSides <;> decide +kernel

end LJBoxCerts

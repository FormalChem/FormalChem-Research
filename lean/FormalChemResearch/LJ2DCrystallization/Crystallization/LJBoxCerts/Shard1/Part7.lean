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

theorem box_25 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (32/25) (67/50)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_26 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (67/50) (7/5)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_27 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (7/5) (73/50)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_28 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (73/50) (38/25)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_29 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (38/25) (79/50)) 6 = true := by
  apply ofSides <;> decide +kernel

end LJBoxCerts

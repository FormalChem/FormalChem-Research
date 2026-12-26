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

theorem box_0 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (1/25) (38/375)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_1 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (38/375) (61/375)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_2 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (61/375) (28/125)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_3 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (28/125) (107/375)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_4 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (107/375) (26/75)) 6 = true := by
  apply ofSides <;> decide +kernel

end LJBoxCerts

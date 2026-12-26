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

theorem box_5 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (26/75) (51/125)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_6 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (51/125) (176/375)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_7 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (176/375) (199/375)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_8 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (199/375) (74/125)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_9 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (74/125) (49/75)) 6 = true := by
  apply ofSides <;> decide +kernel

end LJBoxCerts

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

theorem box_10 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (49/75) (268/375)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_11 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (268/375) (97/125)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_12 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (97/125) (314/375)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_13 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (314/375) (217/250)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_14 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (217/250) (337/375)) 6 = true := by
  apply ofSides <;> decide +kernel

end LJBoxCerts

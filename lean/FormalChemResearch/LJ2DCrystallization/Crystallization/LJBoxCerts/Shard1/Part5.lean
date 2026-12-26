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

theorem box_15 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (337/375) (697/750)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_16 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (697/750) (1417/1500)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_17 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (1417/1500) (24/25)) 6 = true := by
  apply ofSides <;> decide +kernel

theorem box_18 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (24/25) (1)) 6 = true := by
  decide +kernel

theorem box_19 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (1) (26/25)) 6 = true := by
  decide +kernel

end LJBoxCerts

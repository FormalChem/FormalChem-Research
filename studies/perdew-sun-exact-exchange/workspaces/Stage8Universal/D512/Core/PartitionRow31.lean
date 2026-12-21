import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow93 : matched (rowBoxes93) (rowTrees93) = true := by decide +kernel
theorem lenRow93 : (rowBoxes93).length = 194 ∧ (rowTrees93).length = 194 := by decide +kernel
theorem sizeRow93 : (rowTrees93.map Tree.size).sum = 206 := by decide +kernel

theorem matchedRow94 : matched (rowBoxes94) (rowTrees94) = true := by decide +kernel
theorem lenRow94 : (rowBoxes94).length = 194 ∧ (rowTrees94).length = 194 := by decide +kernel
theorem sizeRow94 : (rowTrees94.map Tree.size).sum = 206 := by decide +kernel

theorem matchedRow95 : matched (rowBoxes95) (rowTrees95) = true := by decide +kernel
theorem lenRow95 : (rowBoxes95).length = 194 ∧ (rowTrees95).length = 194 := by decide +kernel
theorem sizeRow95 : (rowTrees95.map Tree.size).sum = 210 := by decide +kernel

end Stage8Universal.D512

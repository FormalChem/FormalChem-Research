import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow39 : matched (rowBoxes39) (rowTrees39) = true := by decide +kernel
theorem lenRow39 : (rowBoxes39).length = 194 ∧ (rowTrees39).length = 194 := by decide +kernel
theorem sizeRow39 : (rowTrees39.map Tree.size).sum = 287 := by decide +kernel

theorem matchedRow40 : matched (rowBoxes40) (rowTrees40) = true := by decide +kernel
theorem lenRow40 : (rowBoxes40).length = 194 ∧ (rowTrees40).length = 194 := by decide +kernel
theorem sizeRow40 : (rowTrees40.map Tree.size).sum = 285 := by decide +kernel

theorem matchedRow41 : matched (rowBoxes41) (rowTrees41) = true := by decide +kernel
theorem lenRow41 : (rowBoxes41).length = 194 ∧ (rowTrees41).length = 194 := by decide +kernel
theorem sizeRow41 : (rowTrees41.map Tree.size).sum = 276 := by decide +kernel

end Stage8Universal.D512

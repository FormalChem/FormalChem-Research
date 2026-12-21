import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow54 : matched (rowBoxes54) (rowTrees54) = true := by decide +kernel
theorem lenRow54 : (rowBoxes54).length = 194 ∧ (rowTrees54).length = 194 := by decide +kernel
theorem sizeRow54 : (rowTrees54.map Tree.size).sum = 306 := by decide +kernel

theorem matchedRow55 : matched (rowBoxes55) (rowTrees55) = true := by decide +kernel
theorem lenRow55 : (rowBoxes55).length = 194 ∧ (rowTrees55).length = 194 := by decide +kernel
theorem sizeRow55 : (rowTrees55.map Tree.size).sum = 316 := by decide +kernel

theorem matchedRow56 : matched (rowBoxes56) (rowTrees56) = true := by decide +kernel
theorem lenRow56 : (rowBoxes56).length = 194 ∧ (rowTrees56).length = 194 := by decide +kernel
theorem sizeRow56 : (rowTrees56.map Tree.size).sum = 291 := by decide +kernel

end Stage8Universal.D512

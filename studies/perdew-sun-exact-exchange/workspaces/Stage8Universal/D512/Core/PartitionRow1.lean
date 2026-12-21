import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow3 : matched (rowBoxes3) (rowTrees3) = true := by decide +kernel
theorem lenRow3 : (rowBoxes3).length = 194 ∧ (rowTrees3).length = 194 := by decide +kernel
theorem sizeRow3 : (rowTrees3.map Tree.size).sum = 399 := by decide +kernel

theorem matchedRow4 : matched (rowBoxes4) (rowTrees4) = true := by decide +kernel
theorem lenRow4 : (rowBoxes4).length = 194 ∧ (rowTrees4).length = 194 := by decide +kernel
theorem sizeRow4 : (rowTrees4.map Tree.size).sum = 773 := by decide +kernel

theorem matchedRow5 : matched (rowBoxes5) (rowTrees5) = true := by decide +kernel
theorem lenRow5 : (rowBoxes5).length = 194 ∧ (rowTrees5).length = 194 := by decide +kernel
theorem sizeRow5 : (rowTrees5.map Tree.size).sum = 955 := by decide +kernel

end Stage8Universal.D512

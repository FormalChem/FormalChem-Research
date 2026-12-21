import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow9 : matched (rowBoxes9) (rowTrees9) = true := by decide +kernel
theorem lenRow9 : (rowBoxes9).length = 194 ∧ (rowTrees9).length = 194 := by decide +kernel
theorem sizeRow9 : (rowTrees9.map Tree.size).sum = 497 := by decide +kernel

theorem matchedRow10 : matched (rowBoxes10) (rowTrees10) = true := by decide +kernel
theorem lenRow10 : (rowBoxes10).length = 194 ∧ (rowTrees10).length = 194 := by decide +kernel
theorem sizeRow10 : (rowTrees10.map Tree.size).sum = 589 := by decide +kernel

theorem matchedRow11 : matched (rowBoxes11) (rowTrees11) = true := by decide +kernel
theorem lenRow11 : (rowBoxes11).length = 194 ∧ (rowTrees11).length = 194 := by decide +kernel
theorem sizeRow11 : (rowTrees11.map Tree.size).sum = 437 := by decide +kernel

end Stage8Universal.D512

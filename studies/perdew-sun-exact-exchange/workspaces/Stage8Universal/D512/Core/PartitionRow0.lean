import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow0 : matched (rowBoxes0) (rowTrees0) = true := by decide +kernel
theorem lenRow0 : (rowBoxes0).length = 194 ∧ (rowTrees0).length = 194 := by decide +kernel
theorem sizeRow0 : (rowTrees0.map Tree.size).sum = 1528 := by decide +kernel

theorem matchedRow1 : matched (rowBoxes1) (rowTrees1) = true := by decide +kernel
theorem lenRow1 : (rowBoxes1).length = 194 ∧ (rowTrees1).length = 194 := by decide +kernel
theorem sizeRow1 : (rowTrees1.map Tree.size).sum = 1705 := by decide +kernel

theorem matchedRow2 : matched (rowBoxes2) (rowTrees2) = true := by decide +kernel
theorem lenRow2 : (rowBoxes2).length = 194 ∧ (rowTrees2).length = 194 := by decide +kernel
theorem sizeRow2 : (rowTrees2.map Tree.size).sum = 553 := by decide +kernel

end Stage8Universal.D512

import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow90 : matched (rowBoxes90) (rowTrees90) = true := by decide +kernel
theorem lenRow90 : (rowBoxes90).length = 194 ∧ (rowTrees90).length = 194 := by decide +kernel
theorem sizeRow90 : (rowTrees90.map Tree.size).sum = 631 := by decide +kernel

theorem matchedRow91 : matched (rowBoxes91) (rowTrees91) = true := by decide +kernel
theorem lenRow91 : (rowBoxes91).length = 194 ∧ (rowTrees91).length = 194 := by decide +kernel
theorem sizeRow91 : (rowTrees91.map Tree.size).sum = 614 := by decide +kernel

theorem matchedRow92 : matched (rowBoxes92) (rowTrees92) = true := by decide +kernel
theorem lenRow92 : (rowBoxes92).length = 194 ∧ (rowTrees92).length = 194 := by decide +kernel
theorem sizeRow92 : (rowTrees92.map Tree.size).sum = 233 := by decide +kernel

end Stage8Universal.D512

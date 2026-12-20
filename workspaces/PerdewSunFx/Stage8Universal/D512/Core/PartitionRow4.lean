import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow12 : matched (rowBoxes12) (rowTrees12) = true := by decide +kernel
theorem lenRow12 : (rowBoxes12).length = 194 ∧ (rowTrees12).length = 194 := by decide +kernel
theorem sizeRow12 : (rowTrees12.map Tree.size).sum = 388 := by decide +kernel

theorem matchedRow13 : matched (rowBoxes13) (rowTrees13) = true := by decide +kernel
theorem lenRow13 : (rowBoxes13).length = 194 ∧ (rowTrees13).length = 194 := by decide +kernel
theorem sizeRow13 : (rowTrees13.map Tree.size).sum = 399 := by decide +kernel

theorem matchedRow14 : matched (rowBoxes14) (rowTrees14) = true := by decide +kernel
theorem lenRow14 : (rowBoxes14).length = 194 ∧ (rowTrees14).length = 194 := by decide +kernel
theorem sizeRow14 : (rowTrees14.map Tree.size).sum = 446 := by decide +kernel

end Stage8Universal.D512

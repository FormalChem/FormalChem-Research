import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow87 : matched (rowBoxes87) (rowTrees87) = true := by decide +kernel
theorem lenRow87 : (rowBoxes87).length = 194 ∧ (rowTrees87).length = 194 := by decide +kernel
theorem sizeRow87 : (rowTrees87.map Tree.size).sum = 545 := by decide +kernel

theorem matchedRow88 : matched (rowBoxes88) (rowTrees88) = true := by decide +kernel
theorem lenRow88 : (rowBoxes88).length = 194 ∧ (rowTrees88).length = 194 := by decide +kernel
theorem sizeRow88 : (rowTrees88.map Tree.size).sum = 545 := by decide +kernel

theorem matchedRow89 : matched (rowBoxes89) (rowTrees89) = true := by decide +kernel
theorem lenRow89 : (rowBoxes89).length = 194 ∧ (rowTrees89).length = 194 := by decide +kernel
theorem sizeRow89 : (rowTrees89.map Tree.size).sum = 596 := by decide +kernel

end Stage8Universal.D512

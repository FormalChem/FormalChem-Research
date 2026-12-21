import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow63 : matched (rowBoxes63) (rowTrees63) = true := by decide +kernel
theorem lenRow63 : (rowBoxes63).length = 194 ∧ (rowTrees63).length = 194 := by decide +kernel
theorem sizeRow63 : (rowTrees63.map Tree.size).sum = 306 := by decide +kernel

theorem matchedRow64 : matched (rowBoxes64) (rowTrees64) = true := by decide +kernel
theorem lenRow64 : (rowBoxes64).length = 194 ∧ (rowTrees64).length = 194 := by decide +kernel
theorem sizeRow64 : (rowTrees64.map Tree.size).sum = 313 := by decide +kernel

theorem matchedRow65 : matched (rowBoxes65) (rowTrees65) = true := by decide +kernel
theorem lenRow65 : (rowBoxes65).length = 194 ∧ (rowTrees65).length = 194 := by decide +kernel
theorem sizeRow65 : (rowTrees65.map Tree.size).sum = 327 := by decide +kernel

end Stage8Universal.D512

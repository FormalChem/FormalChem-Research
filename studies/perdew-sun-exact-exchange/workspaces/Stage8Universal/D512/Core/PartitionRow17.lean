import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow51 : matched (rowBoxes51) (rowTrees51) = true := by decide +kernel
theorem lenRow51 : (rowBoxes51).length = 194 ∧ (rowTrees51).length = 194 := by decide +kernel
theorem sizeRow51 : (rowTrees51.map Tree.size).sum = 293 := by decide +kernel

theorem matchedRow52 : matched (rowBoxes52) (rowTrees52) = true := by decide +kernel
theorem lenRow52 : (rowBoxes52).length = 194 ∧ (rowTrees52).length = 194 := by decide +kernel
theorem sizeRow52 : (rowTrees52.map Tree.size).sum = 340 := by decide +kernel

theorem matchedRow53 : matched (rowBoxes53) (rowTrees53) = true := by decide +kernel
theorem lenRow53 : (rowBoxes53).length = 194 ∧ (rowTrees53).length = 194 := by decide +kernel
theorem sizeRow53 : (rowTrees53.map Tree.size).sum = 292 := by decide +kernel

end Stage8Universal.D512

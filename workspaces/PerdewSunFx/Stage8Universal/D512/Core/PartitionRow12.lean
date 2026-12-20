import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow36 : matched (rowBoxes36) (rowTrees36) = true := by decide +kernel
theorem lenRow36 : (rowBoxes36).length = 194 ∧ (rowTrees36).length = 194 := by decide +kernel
theorem sizeRow36 : (rowTrees36.map Tree.size).sum = 255 := by decide +kernel

theorem matchedRow37 : matched (rowBoxes37) (rowTrees37) = true := by decide +kernel
theorem lenRow37 : (rowBoxes37).length = 194 ∧ (rowTrees37).length = 194 := by decide +kernel
theorem sizeRow37 : (rowTrees37.map Tree.size).sum = 272 := by decide +kernel

theorem matchedRow38 : matched (rowBoxes38) (rowTrees38) = true := by decide +kernel
theorem lenRow38 : (rowBoxes38).length = 194 ∧ (rowTrees38).length = 194 := by decide +kernel
theorem sizeRow38 : (rowTrees38.map Tree.size).sum = 285 := by decide +kernel

end Stage8Universal.D512

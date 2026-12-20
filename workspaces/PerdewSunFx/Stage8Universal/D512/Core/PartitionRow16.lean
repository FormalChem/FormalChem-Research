import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow48 : matched (rowBoxes48) (rowTrees48) = true := by decide +kernel
theorem lenRow48 : (rowBoxes48).length = 194 ∧ (rowTrees48).length = 194 := by decide +kernel
theorem sizeRow48 : (rowTrees48.map Tree.size).sum = 282 := by decide +kernel

theorem matchedRow49 : matched (rowBoxes49) (rowTrees49) = true := by decide +kernel
theorem lenRow49 : (rowBoxes49).length = 194 ∧ (rowTrees49).length = 194 := by decide +kernel
theorem sizeRow49 : (rowTrees49.map Tree.size).sum = 276 := by decide +kernel

theorem matchedRow50 : matched (rowBoxes50) (rowTrees50) = true := by decide +kernel
theorem lenRow50 : (rowBoxes50).length = 194 ∧ (rowTrees50).length = 194 := by decide +kernel
theorem sizeRow50 : (rowTrees50.map Tree.size).sum = 273 := by decide +kernel

end Stage8Universal.D512

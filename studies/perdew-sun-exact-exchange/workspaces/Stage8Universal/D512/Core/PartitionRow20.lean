import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow60 : matched (rowBoxes60) (rowTrees60) = true := by decide +kernel
theorem lenRow60 : (rowBoxes60).length = 194 ∧ (rowTrees60).length = 194 := by decide +kernel
theorem sizeRow60 : (rowTrees60.map Tree.size).sum = 274 := by decide +kernel

theorem matchedRow61 : matched (rowBoxes61) (rowTrees61) = true := by decide +kernel
theorem lenRow61 : (rowBoxes61).length = 194 ∧ (rowTrees61).length = 194 := by decide +kernel
theorem sizeRow61 : (rowTrees61.map Tree.size).sum = 281 := by decide +kernel

theorem matchedRow62 : matched (rowBoxes62) (rowTrees62) = true := by decide +kernel
theorem lenRow62 : (rowBoxes62).length = 194 ∧ (rowTrees62).length = 194 := by decide +kernel
theorem sizeRow62 : (rowTrees62.map Tree.size).sum = 310 := by decide +kernel

end Stage8Universal.D512

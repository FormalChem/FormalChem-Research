import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow66 : matched (rowBoxes66) (rowTrees66) = true := by decide +kernel
theorem lenRow66 : (rowBoxes66).length = 194 ∧ (rowTrees66).length = 194 := by decide +kernel
theorem sizeRow66 : (rowTrees66.map Tree.size).sum = 387 := by decide +kernel

theorem matchedRow67 : matched (rowBoxes67) (rowTrees67) = true := by decide +kernel
theorem lenRow67 : (rowBoxes67).length = 194 ∧ (rowTrees67).length = 194 := by decide +kernel
theorem sizeRow67 : (rowTrees67.map Tree.size).sum = 316 := by decide +kernel

theorem matchedRow68 : matched (rowBoxes68) (rowTrees68) = true := by decide +kernel
theorem lenRow68 : (rowBoxes68).length = 194 ∧ (rowTrees68).length = 194 := by decide +kernel
theorem sizeRow68 : (rowTrees68.map Tree.size).sum = 320 := by decide +kernel

end Stage8Universal.D512

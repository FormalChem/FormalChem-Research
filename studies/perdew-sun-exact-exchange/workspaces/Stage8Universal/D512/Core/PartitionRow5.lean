import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow15 : matched (rowBoxes15) (rowTrees15) = true := by decide +kernel
theorem lenRow15 : (rowBoxes15).length = 194 ∧ (rowTrees15).length = 194 := by decide +kernel
theorem sizeRow15 : (rowTrees15.map Tree.size).sum = 480 := by decide +kernel

theorem matchedRow16 : matched (rowBoxes16) (rowTrees16) = true := by decide +kernel
theorem lenRow16 : (rowBoxes16).length = 194 ∧ (rowTrees16).length = 194 := by decide +kernel
theorem sizeRow16 : (rowTrees16.map Tree.size).sum = 453 := by decide +kernel

theorem matchedRow17 : matched (rowBoxes17) (rowTrees17) = true := by decide +kernel
theorem lenRow17 : (rowBoxes17).length = 194 ∧ (rowTrees17).length = 194 := by decide +kernel
theorem sizeRow17 : (rowTrees17.map Tree.size).sum = 395 := by decide +kernel

end Stage8Universal.D512

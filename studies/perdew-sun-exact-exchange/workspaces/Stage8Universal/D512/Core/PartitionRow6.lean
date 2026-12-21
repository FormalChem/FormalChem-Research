import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow18 : matched (rowBoxes18) (rowTrees18) = true := by decide +kernel
theorem lenRow18 : (rowBoxes18).length = 194 ∧ (rowTrees18).length = 194 := by decide +kernel
theorem sizeRow18 : (rowTrees18.map Tree.size).sum = 355 := by decide +kernel

theorem matchedRow19 : matched (rowBoxes19) (rowTrees19) = true := by decide +kernel
theorem lenRow19 : (rowBoxes19).length = 194 ∧ (rowTrees19).length = 194 := by decide +kernel
theorem sizeRow19 : (rowTrees19.map Tree.size).sum = 353 := by decide +kernel

theorem matchedRow20 : matched (rowBoxes20) (rowTrees20) = true := by decide +kernel
theorem lenRow20 : (rowBoxes20).length = 194 ∧ (rowTrees20).length = 194 := by decide +kernel
theorem sizeRow20 : (rowTrees20.map Tree.size).sum = 379 := by decide +kernel

end Stage8Universal.D512

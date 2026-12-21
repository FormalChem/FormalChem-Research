import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow57 : matched (rowBoxes57) (rowTrees57) = true := by decide +kernel
theorem lenRow57 : (rowBoxes57).length = 194 ∧ (rowTrees57).length = 194 := by decide +kernel
theorem sizeRow57 : (rowTrees57.map Tree.size).sum = 310 := by decide +kernel

theorem matchedRow58 : matched (rowBoxes58) (rowTrees58) = true := by decide +kernel
theorem lenRow58 : (rowBoxes58).length = 194 ∧ (rowTrees58).length = 194 := by decide +kernel
theorem sizeRow58 : (rowTrees58.map Tree.size).sum = 324 := by decide +kernel

theorem matchedRow59 : matched (rowBoxes59) (rowTrees59) = true := by decide +kernel
theorem lenRow59 : (rowBoxes59).length = 194 ∧ (rowTrees59).length = 194 := by decide +kernel
theorem sizeRow59 : (rowTrees59.map Tree.size).sum = 285 := by decide +kernel

end Stage8Universal.D512

import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow21 : matched (rowBoxes21) (rowTrees21) = true := by decide +kernel
theorem lenRow21 : (rowBoxes21).length = 194 ∧ (rowTrees21).length = 194 := by decide +kernel
theorem sizeRow21 : (rowTrees21.map Tree.size).sum = 461 := by decide +kernel

theorem matchedRow22 : matched (rowBoxes22) (rowTrees22) = true := by decide +kernel
theorem lenRow22 : (rowBoxes22).length = 194 ∧ (rowTrees22).length = 194 := by decide +kernel
theorem sizeRow22 : (rowTrees22.map Tree.size).sum = 352 := by decide +kernel

theorem matchedRow23 : matched (rowBoxes23) (rowTrees23) = true := by decide +kernel
theorem lenRow23 : (rowBoxes23).length = 194 ∧ (rowTrees23).length = 194 := by decide +kernel
theorem sizeRow23 : (rowTrees23.map Tree.size).sum = 317 := by decide +kernel

end Stage8Universal.D512

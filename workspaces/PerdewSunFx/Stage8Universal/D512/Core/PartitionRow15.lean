import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow45 : matched (rowBoxes45) (rowTrees45) = true := by decide +kernel
theorem lenRow45 : (rowBoxes45).length = 194 ∧ (rowTrees45).length = 194 := by decide +kernel
theorem sizeRow45 : (rowTrees45.map Tree.size).sum = 305 := by decide +kernel

theorem matchedRow46 : matched (rowBoxes46) (rowTrees46) = true := by decide +kernel
theorem lenRow46 : (rowBoxes46).length = 194 ∧ (rowTrees46).length = 194 := by decide +kernel
theorem sizeRow46 : (rowTrees46.map Tree.size).sum = 287 := by decide +kernel

theorem matchedRow47 : matched (rowBoxes47) (rowTrees47) = true := by decide +kernel
theorem lenRow47 : (rowBoxes47).length = 194 ∧ (rowTrees47).length = 194 := by decide +kernel
theorem sizeRow47 : (rowTrees47.map Tree.size).sum = 279 := by decide +kernel

end Stage8Universal.D512

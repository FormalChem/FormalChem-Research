import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow30 : matched (rowBoxes30) (rowTrees30) = true := by decide +kernel
theorem lenRow30 : (rowBoxes30).length = 194 ∧ (rowTrees30).length = 194 := by decide +kernel
theorem sizeRow30 : (rowTrees30.map Tree.size).sum = 292 := by decide +kernel

theorem matchedRow31 : matched (rowBoxes31) (rowTrees31) = true := by decide +kernel
theorem lenRow31 : (rowBoxes31).length = 194 ∧ (rowTrees31).length = 194 := by decide +kernel
theorem sizeRow31 : (rowTrees31.map Tree.size).sum = 300 := by decide +kernel

theorem matchedRow32 : matched (rowBoxes32) (rowTrees32) = true := by decide +kernel
theorem lenRow32 : (rowBoxes32).length = 194 ∧ (rowTrees32).length = 194 := by decide +kernel
theorem sizeRow32 : (rowTrees32.map Tree.size).sum = 297 := by decide +kernel

end Stage8Universal.D512

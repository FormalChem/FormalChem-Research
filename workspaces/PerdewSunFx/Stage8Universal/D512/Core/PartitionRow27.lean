import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow81 : matched (rowBoxes81) (rowTrees81) = true := by decide +kernel
theorem lenRow81 : (rowBoxes81).length = 194 ∧ (rowTrees81).length = 194 := by decide +kernel
theorem sizeRow81 : (rowTrees81.map Tree.size).sum = 724 := by decide +kernel

theorem matchedRow82 : matched (rowBoxes82) (rowTrees82) = true := by decide +kernel
theorem lenRow82 : (rowBoxes82).length = 194 ∧ (rowTrees82).length = 194 := by decide +kernel
theorem sizeRow82 : (rowTrees82.map Tree.size).sum = 855 := by decide +kernel

theorem matchedRow83 : matched (rowBoxes83) (rowTrees83) = true := by decide +kernel
theorem lenRow83 : (rowBoxes83).length = 194 ∧ (rowTrees83).length = 194 := by decide +kernel
theorem sizeRow83 : (rowTrees83.map Tree.size).sum = 898 := by decide +kernel

end Stage8Universal.D512

import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow33 : matched (rowBoxes33) (rowTrees33) = true := by decide +kernel
theorem lenRow33 : (rowBoxes33).length = 194 ∧ (rowTrees33).length = 194 := by decide +kernel
theorem sizeRow33 : (rowTrees33.map Tree.size).sum = 302 := by decide +kernel

theorem matchedRow34 : matched (rowBoxes34) (rowTrees34) = true := by decide +kernel
theorem lenRow34 : (rowBoxes34).length = 194 ∧ (rowTrees34).length = 194 := by decide +kernel
theorem sizeRow34 : (rowTrees34.map Tree.size).sum = 281 := by decide +kernel

theorem matchedRow35 : matched (rowBoxes35) (rowTrees35) = true := by decide +kernel
theorem lenRow35 : (rowBoxes35).length = 194 ∧ (rowTrees35).length = 194 := by decide +kernel
theorem sizeRow35 : (rowTrees35.map Tree.size).sum = 257 := by decide +kernel

end Stage8Universal.D512

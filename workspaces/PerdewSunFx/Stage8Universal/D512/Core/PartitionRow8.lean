import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow24 : matched (rowBoxes24) (rowTrees24) = true := by decide +kernel
theorem lenRow24 : (rowBoxes24).length = 194 ∧ (rowTrees24).length = 194 := by decide +kernel
theorem sizeRow24 : (rowTrees24.map Tree.size).sum = 317 := by decide +kernel

theorem matchedRow25 : matched (rowBoxes25) (rowTrees25) = true := by decide +kernel
theorem lenRow25 : (rowBoxes25).length = 194 ∧ (rowTrees25).length = 194 := by decide +kernel
theorem sizeRow25 : (rowTrees25.map Tree.size).sum = 310 := by decide +kernel

theorem matchedRow26 : matched (rowBoxes26) (rowTrees26) = true := by decide +kernel
theorem lenRow26 : (rowBoxes26).length = 194 ∧ (rowTrees26).length = 194 := by decide +kernel
theorem sizeRow26 : (rowTrees26.map Tree.size).sum = 316 := by decide +kernel

end Stage8Universal.D512

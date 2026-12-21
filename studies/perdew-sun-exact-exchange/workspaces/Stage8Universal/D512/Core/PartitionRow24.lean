import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow72 : matched (rowBoxes72) (rowTrees72) = true := by decide +kernel
theorem lenRow72 : (rowBoxes72).length = 194 ∧ (rowTrees72).length = 194 := by decide +kernel
theorem sizeRow72 : (rowTrees72.map Tree.size).sum = 317 := by decide +kernel

theorem matchedRow73 : matched (rowBoxes73) (rowTrees73) = true := by decide +kernel
theorem lenRow73 : (rowBoxes73).length = 194 ∧ (rowTrees73).length = 194 := by decide +kernel
theorem sizeRow73 : (rowTrees73.map Tree.size).sum = 332 := by decide +kernel

theorem matchedRow74 : matched (rowBoxes74) (rowTrees74) = true := by decide +kernel
theorem lenRow74 : (rowBoxes74).length = 194 ∧ (rowTrees74).length = 194 := by decide +kernel
theorem sizeRow74 : (rowTrees74.map Tree.size).sum = 348 := by decide +kernel

end Stage8Universal.D512

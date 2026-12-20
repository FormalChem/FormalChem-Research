import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow69 : matched (rowBoxes69) (rowTrees69) = true := by decide +kernel
theorem lenRow69 : (rowBoxes69).length = 194 ∧ (rowTrees69).length = 194 := by decide +kernel
theorem sizeRow69 : (rowTrees69.map Tree.size).sum = 301 := by decide +kernel

theorem matchedRow70 : matched (rowBoxes70) (rowTrees70) = true := by decide +kernel
theorem lenRow70 : (rowBoxes70).length = 194 ∧ (rowTrees70).length = 194 := by decide +kernel
theorem sizeRow70 : (rowTrees70.map Tree.size).sum = 281 := by decide +kernel

theorem matchedRow71 : matched (rowBoxes71) (rowTrees71) = true := by decide +kernel
theorem lenRow71 : (rowBoxes71).length = 194 ∧ (rowTrees71).length = 194 := by decide +kernel
theorem sizeRow71 : (rowTrees71.map Tree.size).sum = 307 := by decide +kernel

end Stage8Universal.D512

import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow6 : matched (rowBoxes6) (rowTrees6) = true := by decide +kernel
theorem lenRow6 : (rowBoxes6).length = 194 ∧ (rowTrees6).length = 194 := by decide +kernel
theorem sizeRow6 : (rowTrees6.map Tree.size).sum = 500 := by decide +kernel

theorem matchedRow7 : matched (rowBoxes7) (rowTrees7) = true := by decide +kernel
theorem lenRow7 : (rowBoxes7).length = 194 ∧ (rowTrees7).length = 194 := by decide +kernel
theorem sizeRow7 : (rowTrees7.map Tree.size).sum = 385 := by decide +kernel

theorem matchedRow8 : matched (rowBoxes8) (rowTrees8) = true := by decide +kernel
theorem lenRow8 : (rowBoxes8).length = 194 ∧ (rowTrees8).length = 194 := by decide +kernel
theorem sizeRow8 : (rowTrees8.map Tree.size).sum = 457 := by decide +kernel

end Stage8Universal.D512

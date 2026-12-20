import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow75 : matched (rowBoxes75) (rowTrees75) = true := by decide +kernel
theorem lenRow75 : (rowBoxes75).length = 194 ∧ (rowTrees75).length = 194 := by decide +kernel
theorem sizeRow75 : (rowTrees75.map Tree.size).sum = 329 := by decide +kernel

theorem matchedRow76 : matched (rowBoxes76) (rowTrees76) = true := by decide +kernel
theorem lenRow76 : (rowBoxes76).length = 194 ∧ (rowTrees76).length = 194 := by decide +kernel
theorem sizeRow76 : (rowTrees76.map Tree.size).sum = 305 := by decide +kernel

theorem matchedRow77 : matched (rowBoxes77) (rowTrees77) = true := by decide +kernel
theorem lenRow77 : (rowBoxes77).length = 194 ∧ (rowTrees77).length = 194 := by decide +kernel
theorem sizeRow77 : (rowTrees77.map Tree.size).sum = 275 := by decide +kernel

end Stage8Universal.D512

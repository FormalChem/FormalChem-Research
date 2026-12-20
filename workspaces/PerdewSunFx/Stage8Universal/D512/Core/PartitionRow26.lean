import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow78 : matched (rowBoxes78) (rowTrees78) = true := by decide +kernel
theorem lenRow78 : (rowBoxes78).length = 194 ∧ (rowTrees78).length = 194 := by decide +kernel
theorem sizeRow78 : (rowTrees78.map Tree.size).sum = 355 := by decide +kernel

theorem matchedRow79 : matched (rowBoxes79) (rowTrees79) = true := by decide +kernel
theorem lenRow79 : (rowBoxes79).length = 194 ∧ (rowTrees79).length = 194 := by decide +kernel
theorem sizeRow79 : (rowTrees79.map Tree.size).sum = 388 := by decide +kernel

theorem matchedRow80 : matched (rowBoxes80) (rowTrees80) = true := by decide +kernel
theorem lenRow80 : (rowBoxes80).length = 194 ∧ (rowTrees80).length = 194 := by decide +kernel
theorem sizeRow80 : (rowTrees80.map Tree.size).sum = 398 := by decide +kernel

end Stage8Universal.D512

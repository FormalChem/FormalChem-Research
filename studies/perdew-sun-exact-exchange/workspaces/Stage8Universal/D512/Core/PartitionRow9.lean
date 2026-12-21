import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow27 : matched (rowBoxes27) (rowTrees27) = true := by decide +kernel
theorem lenRow27 : (rowBoxes27).length = 194 ∧ (rowTrees27).length = 194 := by decide +kernel
theorem sizeRow27 : (rowTrees27.map Tree.size).sum = 323 := by decide +kernel

theorem matchedRow28 : matched (rowBoxes28) (rowTrees28) = true := by decide +kernel
theorem lenRow28 : (rowBoxes28).length = 194 ∧ (rowTrees28).length = 194 := by decide +kernel
theorem sizeRow28 : (rowTrees28.map Tree.size).sum = 295 := by decide +kernel

theorem matchedRow29 : matched (rowBoxes29) (rowTrees29) = true := by decide +kernel
theorem lenRow29 : (rowBoxes29).length = 194 ∧ (rowTrees29).length = 194 := by decide +kernel
theorem sizeRow29 : (rowTrees29.map Tree.size).sum = 308 := by decide +kernel

end Stage8Universal.D512

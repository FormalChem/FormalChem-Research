import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow42 : matched (rowBoxes42) (rowTrees42) = true := by decide +kernel
theorem lenRow42 : (rowBoxes42).length = 194 ∧ (rowTrees42).length = 194 := by decide +kernel
theorem sizeRow42 : (rowTrees42.map Tree.size).sum = 289 := by decide +kernel

theorem matchedRow43 : matched (rowBoxes43) (rowTrees43) = true := by decide +kernel
theorem lenRow43 : (rowBoxes43).length = 194 ∧ (rowTrees43).length = 194 := by decide +kernel
theorem sizeRow43 : (rowTrees43.map Tree.size).sum = 283 := by decide +kernel

theorem matchedRow44 : matched (rowBoxes44) (rowTrees44) = true := by decide +kernel
theorem lenRow44 : (rowBoxes44).length = 194 ∧ (rowTrees44).length = 194 := by decide +kernel
theorem sizeRow44 : (rowTrees44.map Tree.size).sum = 289 := by decide +kernel

end Stage8Universal.D512

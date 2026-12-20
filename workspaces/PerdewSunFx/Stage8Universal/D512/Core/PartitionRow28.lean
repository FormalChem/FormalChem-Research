import Stage8Universal.D512.Core.PartitionData

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem matchedRow84 : matched (rowBoxes84) (rowTrees84) = true := by decide +kernel
theorem lenRow84 : (rowBoxes84).length = 194 ∧ (rowTrees84).length = 194 := by decide +kernel
theorem sizeRow84 : (rowTrees84.map Tree.size).sum = 937 := by decide +kernel

theorem matchedRow85 : matched (rowBoxes85) (rowTrees85) = true := by decide +kernel
theorem lenRow85 : (rowBoxes85).length = 194 ∧ (rowTrees85).length = 194 := by decide +kernel
theorem sizeRow85 : (rowTrees85.map Tree.size).sum = 656 := by decide +kernel

theorem matchedRow86 : matched (rowBoxes86) (rowTrees86) = true := by decide +kernel
theorem lenRow86 : (rowBoxes86).length = 194 ∧ (rowTrees86).length = 194 := by decide +kernel
theorem sizeRow86 : (rowTrees86.map Tree.size).sum = 555 := by decide +kernel

end Stage8Universal.D512

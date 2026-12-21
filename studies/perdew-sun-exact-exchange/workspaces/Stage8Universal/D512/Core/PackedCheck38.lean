import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF4
import Stage8Universal.D512.Core.ParamsF5
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf152 : ((factor152.weight : Int), packedFast 1344 factor152.coeff) = packedFactor152 := by decide +kernel
theorem pf153 : ((factor153.weight : Int), packedFast 1344 factor153.coeff) = packedFactor153 := by decide +kernel
theorem pf154 : ((factor154.weight : Int), packedFast 1344 factor154.coeff) = packedFactor154 := by decide +kernel
theorem pf155 : ((factor155.weight : Int), packedFast 1344 factor155.coeff) = packedFactor155 := by decide +kernel
end Stage8Universal.D512

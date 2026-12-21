import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF0
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf20 : ((factor20.weight : Int), packedFast 1344 factor20.coeff) = packedFactor20 := by decide +kernel
theorem pf21 : ((factor21.weight : Int), packedFast 1344 factor21.coeff) = packedFactor21 := by decide +kernel
theorem pf22 : ((factor22.weight : Int), packedFast 1344 factor22.coeff) = packedFactor22 := by decide +kernel
theorem pf23 : ((factor23.weight : Int), packedFast 1344 factor23.coeff) = packedFactor23 := by decide +kernel
end Stage8Universal.D512

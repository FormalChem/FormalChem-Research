import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF2
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf80 : ((factor80.weight : Int), packedFast 1344 factor80.coeff) = packedFactor80 := by decide +kernel
theorem pf81 : ((factor81.weight : Int), packedFast 1344 factor81.coeff) = packedFactor81 := by decide +kernel
theorem pf82 : ((factor82.weight : Int), packedFast 1344 factor82.coeff) = packedFactor82 := by decide +kernel
theorem pf83 : ((factor83.weight : Int), packedFast 1344 factor83.coeff) = packedFactor83 := by decide +kernel
end Stage8Universal.D512

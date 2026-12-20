import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF1
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf56 : ((factor56.weight : Int), packedFast 1344 factor56.coeff) = packedFactor56 := by decide +kernel
theorem pf57 : ((factor57.weight : Int), packedFast 1344 factor57.coeff) = packedFactor57 := by decide +kernel
theorem pf58 : ((factor58.weight : Int), packedFast 1344 factor58.coeff) = packedFactor58 := by decide +kernel
theorem pf59 : ((factor59.weight : Int), packedFast 1344 factor59.coeff) = packedFactor59 := by decide +kernel
end Stage8Universal.D512

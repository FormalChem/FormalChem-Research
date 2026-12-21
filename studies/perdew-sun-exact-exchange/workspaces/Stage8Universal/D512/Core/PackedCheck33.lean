import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF4
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf132 : ((factor132.weight : Int), packedFast 1344 factor132.coeff) = packedFactor132 := by decide +kernel
theorem pf133 : ((factor133.weight : Int), packedFast 1344 factor133.coeff) = packedFactor133 := by decide +kernel
theorem pf134 : ((factor134.weight : Int), packedFast 1344 factor134.coeff) = packedFactor134 := by decide +kernel
theorem pf135 : ((factor135.weight : Int), packedFast 1344 factor135.coeff) = packedFactor135 := by decide +kernel
end Stage8Universal.D512

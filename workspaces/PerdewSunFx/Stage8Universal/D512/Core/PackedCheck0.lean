import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF0
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf0 : ((factor0.weight : Int), packedFast 1344 factor0.coeff) = packedFactor0 := by decide +kernel
theorem pf1 : ((factor1.weight : Int), packedFast 1344 factor1.coeff) = packedFactor1 := by decide +kernel
theorem pf2 : ((factor2.weight : Int), packedFast 1344 factor2.coeff) = packedFactor2 := by decide +kernel
theorem pf3 : ((factor3.weight : Int), packedFast 1344 factor3.coeff) = packedFactor3 := by decide +kernel
end Stage8Universal.D512

import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF0
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf24 : ((factor24.weight : Int), packedFast 1344 factor24.coeff) = packedFactor24 := by decide +kernel
theorem pf25 : ((factor25.weight : Int), packedFast 1344 factor25.coeff) = packedFactor25 := by decide +kernel
theorem pf26 : ((factor26.weight : Int), packedFast 1344 factor26.coeff) = packedFactor26 := by decide +kernel
theorem pf27 : ((factor27.weight : Int), packedFast 1344 factor27.coeff) = packedFactor27 := by decide +kernel
end Stage8Universal.D512

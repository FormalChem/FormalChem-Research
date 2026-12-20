import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF5
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf156 : ((factor156.weight : Int), packedFast 1344 factor156.coeff) = packedFactor156 := by decide +kernel
theorem pf157 : ((factor157.weight : Int), packedFast 1344 factor157.coeff) = packedFactor157 := by decide +kernel
theorem pf158 : ((factor158.weight : Int), packedFast 1344 factor158.coeff) = packedFactor158 := by decide +kernel
theorem pf159 : ((factor159.weight : Int), packedFast 1344 factor159.coeff) = packedFactor159 := by decide +kernel
end Stage8Universal.D512

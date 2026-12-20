import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF2
import Stage8Universal.D512.Core.ParamsF3
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf92 : ((factor92.weight : Int), packedFast 1344 factor92.coeff) = packedFactor92 := by decide +kernel
theorem pf93 : ((factor93.weight : Int), packedFast 1344 factor93.coeff) = packedFactor93 := by decide +kernel
theorem pf94 : ((factor94.weight : Int), packedFast 1344 factor94.coeff) = packedFactor94 := by decide +kernel
theorem pf95 : ((factor95.weight : Int), packedFast 1344 factor95.coeff) = packedFactor95 := by decide +kernel
end Stage8Universal.D512

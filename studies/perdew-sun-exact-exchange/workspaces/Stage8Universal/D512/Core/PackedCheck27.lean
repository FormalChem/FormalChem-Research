import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF3
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf108 : ((factor108.weight : Int), packedFast 1344 factor108.coeff) = packedFactor108 := by decide +kernel
theorem pf109 : ((factor109.weight : Int), packedFast 1344 factor109.coeff) = packedFactor109 := by decide +kernel
theorem pf110 : ((factor110.weight : Int), packedFast 1344 factor110.coeff) = packedFactor110 := by decide +kernel
theorem pf111 : ((factor111.weight : Int), packedFast 1344 factor111.coeff) = packedFactor111 := by decide +kernel
end Stage8Universal.D512

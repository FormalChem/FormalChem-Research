import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF2
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf68 : ((factor68.weight : Int), packedFast 1344 factor68.coeff) = packedFactor68 := by decide +kernel
theorem pf69 : ((factor69.weight : Int), packedFast 1344 factor69.coeff) = packedFactor69 := by decide +kernel
theorem pf70 : ((factor70.weight : Int), packedFast 1344 factor70.coeff) = packedFactor70 := by decide +kernel
theorem pf71 : ((factor71.weight : Int), packedFast 1344 factor71.coeff) = packedFactor71 := by decide +kernel
end Stage8Universal.D512

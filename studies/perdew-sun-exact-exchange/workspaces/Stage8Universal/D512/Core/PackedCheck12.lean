import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF1
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf48 : ((factor48.weight : Int), packedFast 1344 factor48.coeff) = packedFactor48 := by decide +kernel
theorem pf49 : ((factor49.weight : Int), packedFast 1344 factor49.coeff) = packedFactor49 := by decide +kernel
theorem pf50 : ((factor50.weight : Int), packedFast 1344 factor50.coeff) = packedFactor50 := by decide +kernel
theorem pf51 : ((factor51.weight : Int), packedFast 1344 factor51.coeff) = packedFactor51 := by decide +kernel
end Stage8Universal.D512

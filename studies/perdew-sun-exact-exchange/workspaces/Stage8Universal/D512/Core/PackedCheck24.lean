import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF3
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf96 : ((factor96.weight : Int), packedFast 1344 factor96.coeff) = packedFactor96 := by decide +kernel
theorem pf97 : ((factor97.weight : Int), packedFast 1344 factor97.coeff) = packedFactor97 := by decide +kernel
theorem pf98 : ((factor98.weight : Int), packedFast 1344 factor98.coeff) = packedFactor98 := by decide +kernel
theorem pf99 : ((factor99.weight : Int), packedFast 1344 factor99.coeff) = packedFactor99 := by decide +kernel
end Stage8Universal.D512

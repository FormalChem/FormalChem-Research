import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF1
import Stage8Universal.D512.Core.ParamsF2
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf60 : ((factor60.weight : Int), packedFast 1344 factor60.coeff) = packedFactor60 := by decide +kernel
theorem pf61 : ((factor61.weight : Int), packedFast 1344 factor61.coeff) = packedFactor61 := by decide +kernel
theorem pf62 : ((factor62.weight : Int), packedFast 1344 factor62.coeff) = packedFactor62 := by decide +kernel
theorem pf63 : ((factor63.weight : Int), packedFast 1344 factor63.coeff) = packedFactor63 := by decide +kernel
end Stage8Universal.D512

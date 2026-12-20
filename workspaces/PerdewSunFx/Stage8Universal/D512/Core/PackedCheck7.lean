import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF0
import Stage8Universal.D512.Core.ParamsF1
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf28 : ((factor28.weight : Int), packedFast 1344 factor28.coeff) = packedFactor28 := by decide +kernel
theorem pf29 : ((factor29.weight : Int), packedFast 1344 factor29.coeff) = packedFactor29 := by decide +kernel
theorem pf30 : ((factor30.weight : Int), packedFast 1344 factor30.coeff) = packedFactor30 := by decide +kernel
theorem pf31 : ((factor31.weight : Int), packedFast 1344 factor31.coeff) = packedFactor31 := by decide +kernel
end Stage8Universal.D512

import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF0
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf4 : ((factor4.weight : Int), packedFast 1344 factor4.coeff) = packedFactor4 := by decide +kernel
theorem pf5 : ((factor5.weight : Int), packedFast 1344 factor5.coeff) = packedFactor5 := by decide +kernel
theorem pf6 : ((factor6.weight : Int), packedFast 1344 factor6.coeff) = packedFactor6 := by decide +kernel
theorem pf7 : ((factor7.weight : Int), packedFast 1344 factor7.coeff) = packedFactor7 := by decide +kernel
end Stage8Universal.D512

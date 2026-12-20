import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF2
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf88 : ((factor88.weight : Int), packedFast 1344 factor88.coeff) = packedFactor88 := by decide +kernel
theorem pf89 : ((factor89.weight : Int), packedFast 1344 factor89.coeff) = packedFactor89 := by decide +kernel
theorem pf90 : ((factor90.weight : Int), packedFast 1344 factor90.coeff) = packedFactor90 := by decide +kernel
theorem pf91 : ((factor91.weight : Int), packedFast 1344 factor91.coeff) = packedFactor91 := by decide +kernel
end Stage8Universal.D512

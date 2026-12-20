import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF1
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf44 : ((factor44.weight : Int), packedFast 1344 factor44.coeff) = packedFactor44 := by decide +kernel
theorem pf45 : ((factor45.weight : Int), packedFast 1344 factor45.coeff) = packedFactor45 := by decide +kernel
theorem pf46 : ((factor46.weight : Int), packedFast 1344 factor46.coeff) = packedFactor46 := by decide +kernel
theorem pf47 : ((factor47.weight : Int), packedFast 1344 factor47.coeff) = packedFactor47 := by decide +kernel
end Stage8Universal.D512

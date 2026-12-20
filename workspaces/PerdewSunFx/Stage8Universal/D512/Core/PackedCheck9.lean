import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF1
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf36 : ((factor36.weight : Int), packedFast 1344 factor36.coeff) = packedFactor36 := by decide +kernel
theorem pf37 : ((factor37.weight : Int), packedFast 1344 factor37.coeff) = packedFactor37 := by decide +kernel
theorem pf38 : ((factor38.weight : Int), packedFast 1344 factor38.coeff) = packedFactor38 := by decide +kernel
theorem pf39 : ((factor39.weight : Int), packedFast 1344 factor39.coeff) = packedFactor39 := by decide +kernel
end Stage8Universal.D512

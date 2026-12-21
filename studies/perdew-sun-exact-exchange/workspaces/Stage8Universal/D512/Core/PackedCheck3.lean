import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF0
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf12 : ((factor12.weight : Int), packedFast 1344 factor12.coeff) = packedFactor12 := by decide +kernel
theorem pf13 : ((factor13.weight : Int), packedFast 1344 factor13.coeff) = packedFactor13 := by decide +kernel
theorem pf14 : ((factor14.weight : Int), packedFast 1344 factor14.coeff) = packedFactor14 := by decide +kernel
theorem pf15 : ((factor15.weight : Int), packedFast 1344 factor15.coeff) = packedFactor15 := by decide +kernel
end Stage8Universal.D512

import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF2
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf76 : ((factor76.weight : Int), packedFast 1344 factor76.coeff) = packedFactor76 := by decide +kernel
theorem pf77 : ((factor77.weight : Int), packedFast 1344 factor77.coeff) = packedFactor77 := by decide +kernel
theorem pf78 : ((factor78.weight : Int), packedFast 1344 factor78.coeff) = packedFactor78 := by decide +kernel
theorem pf79 : ((factor79.weight : Int), packedFast 1344 factor79.coeff) = packedFactor79 := by decide +kernel
end Stage8Universal.D512

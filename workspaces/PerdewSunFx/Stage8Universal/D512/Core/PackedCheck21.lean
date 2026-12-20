import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF2
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf84 : ((factor84.weight : Int), packedFast 1344 factor84.coeff) = packedFactor84 := by decide +kernel
theorem pf85 : ((factor85.weight : Int), packedFast 1344 factor85.coeff) = packedFactor85 := by decide +kernel
theorem pf86 : ((factor86.weight : Int), packedFast 1344 factor86.coeff) = packedFactor86 := by decide +kernel
theorem pf87 : ((factor87.weight : Int), packedFast 1344 factor87.coeff) = packedFactor87 := by decide +kernel
end Stage8Universal.D512

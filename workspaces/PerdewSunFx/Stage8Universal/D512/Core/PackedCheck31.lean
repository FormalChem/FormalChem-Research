import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF4
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf124 : ((factor124.weight : Int), packedFast 1344 factor124.coeff) = packedFactor124 := by decide +kernel
theorem pf125 : ((factor125.weight : Int), packedFast 1344 factor125.coeff) = packedFactor125 := by decide +kernel
theorem pf126 : ((factor126.weight : Int), packedFast 1344 factor126.coeff) = packedFactor126 := by decide +kernel
theorem pf127 : ((factor127.weight : Int), packedFast 1344 factor127.coeff) = packedFactor127 := by decide +kernel
end Stage8Universal.D512

import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF4
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf128 : ((factor128.weight : Int), packedFast 1344 factor128.coeff) = packedFactor128 := by decide +kernel
theorem pf129 : ((factor129.weight : Int), packedFast 1344 factor129.coeff) = packedFactor129 := by decide +kernel
theorem pf130 : ((factor130.weight : Int), packedFast 1344 factor130.coeff) = packedFactor130 := by decide +kernel
theorem pf131 : ((factor131.weight : Int), packedFast 1344 factor131.coeff) = packedFactor131 := by decide +kernel
end Stage8Universal.D512

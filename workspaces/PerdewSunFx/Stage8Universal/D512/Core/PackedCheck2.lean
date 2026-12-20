import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF0
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf8 : ((factor8.weight : Int), packedFast 1344 factor8.coeff) = packedFactor8 := by decide +kernel
theorem pf9 : ((factor9.weight : Int), packedFast 1344 factor9.coeff) = packedFactor9 := by decide +kernel
theorem pf10 : ((factor10.weight : Int), packedFast 1344 factor10.coeff) = packedFactor10 := by decide +kernel
theorem pf11 : ((factor11.weight : Int), packedFast 1344 factor11.coeff) = packedFactor11 := by decide +kernel
end Stage8Universal.D512

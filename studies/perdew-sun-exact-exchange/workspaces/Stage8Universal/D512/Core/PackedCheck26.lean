import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF3
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf104 : ((factor104.weight : Int), packedFast 1344 factor104.coeff) = packedFactor104 := by decide +kernel
theorem pf105 : ((factor105.weight : Int), packedFast 1344 factor105.coeff) = packedFactor105 := by decide +kernel
theorem pf106 : ((factor106.weight : Int), packedFast 1344 factor106.coeff) = packedFactor106 := by decide +kernel
theorem pf107 : ((factor107.weight : Int), packedFast 1344 factor107.coeff) = packedFactor107 := by decide +kernel
end Stage8Universal.D512

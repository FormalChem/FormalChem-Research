import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF5
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf184 : ((factor184.weight : Int), packedFast 1344 factor184.coeff) = packedFactor184 := by decide +kernel
theorem pf185 : ((factor185.weight : Int), packedFast 1344 factor185.coeff) = packedFactor185 := by decide +kernel
end Stage8Universal.D512

import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF3
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf112 : ((factor112.weight : Int), packedFast 1344 factor112.coeff) = packedFactor112 := by decide +kernel
theorem pf113 : ((factor113.weight : Int), packedFast 1344 factor113.coeff) = packedFactor113 := by decide +kernel
theorem pf114 : ((factor114.weight : Int), packedFast 1344 factor114.coeff) = packedFactor114 := by decide +kernel
theorem pf115 : ((factor115.weight : Int), packedFast 1344 factor115.coeff) = packedFactor115 := by decide +kernel
end Stage8Universal.D512

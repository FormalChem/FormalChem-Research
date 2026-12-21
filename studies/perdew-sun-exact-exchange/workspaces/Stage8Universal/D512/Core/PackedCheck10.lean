import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF1
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf40 : ((factor40.weight : Int), packedFast 1344 factor40.coeff) = packedFactor40 := by decide +kernel
theorem pf41 : ((factor41.weight : Int), packedFast 1344 factor41.coeff) = packedFactor41 := by decide +kernel
theorem pf42 : ((factor42.weight : Int), packedFast 1344 factor42.coeff) = packedFactor42 := by decide +kernel
theorem pf43 : ((factor43.weight : Int), packedFast 1344 factor43.coeff) = packedFactor43 := by decide +kernel
end Stage8Universal.D512

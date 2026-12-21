import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF2
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf72 : ((factor72.weight : Int), packedFast 1344 factor72.coeff) = packedFactor72 := by decide +kernel
theorem pf73 : ((factor73.weight : Int), packedFast 1344 factor73.coeff) = packedFactor73 := by decide +kernel
theorem pf74 : ((factor74.weight : Int), packedFast 1344 factor74.coeff) = packedFactor74 := by decide +kernel
theorem pf75 : ((factor75.weight : Int), packedFast 1344 factor75.coeff) = packedFactor75 := by decide +kernel
end Stage8Universal.D512

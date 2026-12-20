import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF5
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf180 : ((factor180.weight : Int), packedFast 1344 factor180.coeff) = packedFactor180 := by decide +kernel
theorem pf181 : ((factor181.weight : Int), packedFast 1344 factor181.coeff) = packedFactor181 := by decide +kernel
theorem pf182 : ((factor182.weight : Int), packedFast 1344 factor182.coeff) = packedFactor182 := by decide +kernel
theorem pf183 : ((factor183.weight : Int), packedFast 1344 factor183.coeff) = packedFactor183 := by decide +kernel
end Stage8Universal.D512

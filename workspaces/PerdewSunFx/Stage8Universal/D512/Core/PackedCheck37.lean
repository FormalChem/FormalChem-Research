import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF4
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf148 : ((factor148.weight : Int), packedFast 1344 factor148.coeff) = packedFactor148 := by decide +kernel
theorem pf149 : ((factor149.weight : Int), packedFast 1344 factor149.coeff) = packedFactor149 := by decide +kernel
theorem pf150 : ((factor150.weight : Int), packedFast 1344 factor150.coeff) = packedFactor150 := by decide +kernel
theorem pf151 : ((factor151.weight : Int), packedFast 1344 factor151.coeff) = packedFactor151 := by decide +kernel
end Stage8Universal.D512

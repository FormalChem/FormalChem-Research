import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF5
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf176 : ((factor176.weight : Int), packedFast 1344 factor176.coeff) = packedFactor176 := by decide +kernel
theorem pf177 : ((factor177.weight : Int), packedFast 1344 factor177.coeff) = packedFactor177 := by decide +kernel
theorem pf178 : ((factor178.weight : Int), packedFast 1344 factor178.coeff) = packedFactor178 := by decide +kernel
theorem pf179 : ((factor179.weight : Int), packedFast 1344 factor179.coeff) = packedFactor179 := by decide +kernel
end Stage8Universal.D512

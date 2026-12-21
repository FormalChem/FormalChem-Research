import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF3
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf100 : ((factor100.weight : Int), packedFast 1344 factor100.coeff) = packedFactor100 := by decide +kernel
theorem pf101 : ((factor101.weight : Int), packedFast 1344 factor101.coeff) = packedFactor101 := by decide +kernel
theorem pf102 : ((factor102.weight : Int), packedFast 1344 factor102.coeff) = packedFactor102 := by decide +kernel
theorem pf103 : ((factor103.weight : Int), packedFast 1344 factor103.coeff) = packedFactor103 := by decide +kernel
end Stage8Universal.D512

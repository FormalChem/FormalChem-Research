import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF4
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf140 : ((factor140.weight : Int), packedFast 1344 factor140.coeff) = packedFactor140 := by decide +kernel
theorem pf141 : ((factor141.weight : Int), packedFast 1344 factor141.coeff) = packedFactor141 := by decide +kernel
theorem pf142 : ((factor142.weight : Int), packedFast 1344 factor142.coeff) = packedFactor142 := by decide +kernel
theorem pf143 : ((factor143.weight : Int), packedFast 1344 factor143.coeff) = packedFactor143 := by decide +kernel
end Stage8Universal.D512

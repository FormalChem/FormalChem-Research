import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF5
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf168 : ((factor168.weight : Int), packedFast 1344 factor168.coeff) = packedFactor168 := by decide +kernel
theorem pf169 : ((factor169.weight : Int), packedFast 1344 factor169.coeff) = packedFactor169 := by decide +kernel
theorem pf170 : ((factor170.weight : Int), packedFast 1344 factor170.coeff) = packedFactor170 := by decide +kernel
theorem pf171 : ((factor171.weight : Int), packedFast 1344 factor171.coeff) = packedFactor171 := by decide +kernel
end Stage8Universal.D512

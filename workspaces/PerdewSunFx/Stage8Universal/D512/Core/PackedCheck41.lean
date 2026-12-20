import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF5
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf164 : ((factor164.weight : Int), packedFast 1344 factor164.coeff) = packedFactor164 := by decide +kernel
theorem pf165 : ((factor165.weight : Int), packedFast 1344 factor165.coeff) = packedFactor165 := by decide +kernel
theorem pf166 : ((factor166.weight : Int), packedFast 1344 factor166.coeff) = packedFactor166 := by decide +kernel
theorem pf167 : ((factor167.weight : Int), packedFast 1344 factor167.coeff) = packedFactor167 := by decide +kernel
end Stage8Universal.D512

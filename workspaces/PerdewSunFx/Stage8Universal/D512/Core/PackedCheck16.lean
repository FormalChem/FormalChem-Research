import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF2
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf64 : ((factor64.weight : Int), packedFast 1344 factor64.coeff) = packedFactor64 := by decide +kernel
theorem pf65 : ((factor65.weight : Int), packedFast 1344 factor65.coeff) = packedFactor65 := by decide +kernel
theorem pf66 : ((factor66.weight : Int), packedFast 1344 factor66.coeff) = packedFactor66 := by decide +kernel
theorem pf67 : ((factor67.weight : Int), packedFast 1344 factor67.coeff) = packedFactor67 := by decide +kernel
end Stage8Universal.D512

import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF3
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf120 : ((factor120.weight : Int), packedFast 1344 factor120.coeff) = packedFactor120 := by decide +kernel
theorem pf121 : ((factor121.weight : Int), packedFast 1344 factor121.coeff) = packedFactor121 := by decide +kernel
theorem pf122 : ((factor122.weight : Int), packedFast 1344 factor122.coeff) = packedFactor122 := by decide +kernel
theorem pf123 : ((factor123.weight : Int), packedFast 1344 factor123.coeff) = packedFactor123 := by decide +kernel
end Stage8Universal.D512

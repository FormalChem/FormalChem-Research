import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF4
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf144 : ((factor144.weight : Int), packedFast 1344 factor144.coeff) = packedFactor144 := by decide +kernel
theorem pf145 : ((factor145.weight : Int), packedFast 1344 factor145.coeff) = packedFactor145 := by decide +kernel
theorem pf146 : ((factor146.weight : Int), packedFast 1344 factor146.coeff) = packedFactor146 := by decide +kernel
theorem pf147 : ((factor147.weight : Int), packedFast 1344 factor147.coeff) = packedFactor147 := by decide +kernel
end Stage8Universal.D512

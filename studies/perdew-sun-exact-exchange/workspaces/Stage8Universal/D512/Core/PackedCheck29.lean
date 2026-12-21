import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF3
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf116 : ((factor116.weight : Int), packedFast 1344 factor116.coeff) = packedFactor116 := by decide +kernel
theorem pf117 : ((factor117.weight : Int), packedFast 1344 factor117.coeff) = packedFactor117 := by decide +kernel
theorem pf118 : ((factor118.weight : Int), packedFast 1344 factor118.coeff) = packedFactor118 := by decide +kernel
theorem pf119 : ((factor119.weight : Int), packedFast 1344 factor119.coeff) = packedFactor119 := by decide +kernel
end Stage8Universal.D512

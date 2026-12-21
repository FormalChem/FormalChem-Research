import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF4
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf136 : ((factor136.weight : Int), packedFast 1344 factor136.coeff) = packedFactor136 := by decide +kernel
theorem pf137 : ((factor137.weight : Int), packedFast 1344 factor137.coeff) = packedFactor137 := by decide +kernel
theorem pf138 : ((factor138.weight : Int), packedFast 1344 factor138.coeff) = packedFactor138 := by decide +kernel
theorem pf139 : ((factor139.weight : Int), packedFast 1344 factor139.coeff) = packedFactor139 := by decide +kernel
end Stage8Universal.D512

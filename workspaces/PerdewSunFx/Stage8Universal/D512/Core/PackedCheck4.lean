import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF0
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf16 : ((factor16.weight : Int), packedFast 1344 factor16.coeff) = packedFactor16 := by decide +kernel
theorem pf17 : ((factor17.weight : Int), packedFast 1344 factor17.coeff) = packedFactor17 := by decide +kernel
theorem pf18 : ((factor18.weight : Int), packedFast 1344 factor18.coeff) = packedFactor18 := by decide +kernel
theorem pf19 : ((factor19.weight : Int), packedFast 1344 factor19.coeff) = packedFactor19 := by decide +kernel
end Stage8Universal.D512

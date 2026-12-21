import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF1
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf52 : ((factor52.weight : Int), packedFast 1344 factor52.coeff) = packedFactor52 := by decide +kernel
theorem pf53 : ((factor53.weight : Int), packedFast 1344 factor53.coeff) = packedFactor53 := by decide +kernel
theorem pf54 : ((factor54.weight : Int), packedFast 1344 factor54.coeff) = packedFactor54 := by decide +kernel
theorem pf55 : ((factor55.weight : Int), packedFast 1344 factor55.coeff) = packedFactor55 := by decide +kernel
end Stage8Universal.D512

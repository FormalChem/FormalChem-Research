import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF1
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf32 : ((factor32.weight : Int), packedFast 1344 factor32.coeff) = packedFactor32 := by decide +kernel
theorem pf33 : ((factor33.weight : Int), packedFast 1344 factor33.coeff) = packedFactor33 := by decide +kernel
theorem pf34 : ((factor34.weight : Int), packedFast 1344 factor34.coeff) = packedFactor34 := by decide +kernel
theorem pf35 : ((factor35.weight : Int), packedFast 1344 factor35.coeff) = packedFactor35 := by decide +kernel
end Stage8Universal.D512

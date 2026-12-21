import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF5
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf160 : ((factor160.weight : Int), packedFast 1344 factor160.coeff) = packedFactor160 := by decide +kernel
theorem pf161 : ((factor161.weight : Int), packedFast 1344 factor161.coeff) = packedFactor161 := by decide +kernel
theorem pf162 : ((factor162.weight : Int), packedFast 1344 factor162.coeff) = packedFactor162 := by decide +kernel
theorem pf163 : ((factor163.weight : Int), packedFast 1344 factor163.coeff) = packedFactor163 := by decide +kernel
end Stage8Universal.D512

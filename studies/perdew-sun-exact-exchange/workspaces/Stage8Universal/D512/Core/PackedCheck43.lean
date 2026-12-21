import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.PackedB
import Stage8Universal.D512.Core.ParamsF5
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem pf172 : ((factor172.weight : Int), packedFast 1344 factor172.coeff) = packedFactor172 := by decide +kernel
theorem pf173 : ((factor173.weight : Int), packedFast 1344 factor173.coeff) = packedFactor173 := by decide +kernel
theorem pf174 : ((factor174.weight : Int), packedFast 1344 factor174.coeff) = packedFactor174 := by decide +kernel
theorem pf175 : ((factor175.weight : Int), packedFast 1344 factor175.coeff) = packedFactor175 := by decide +kernel
end Stage8Universal.D512

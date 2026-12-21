import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk48 : List Int := [col769, col770, col771, col772, col773, col774, col775, col776, col777, col778, col779, col780, col781, col782, col783, col784]
theorem chunkSum48 : (colsChunk48.map colL1).sum = 161464013175423214 := by decide +kernel

end Stage8Universal.D512

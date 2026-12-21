import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk26 : List Int := [col417, col418, col419, col420, col421, col422, col423, col424, col425, col426, col427, col428, col429, col430, col431, col432]
theorem chunkSum26 : (colsChunk26.map colL1).sum = 28197202117398953297 := by decide +kernel

end Stage8Universal.D512

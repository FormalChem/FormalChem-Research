import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk11 : List Int := [col177, col178, col179, col180, col181, col182, col183, col184, col185, col186, col187, col188, col189, col190, col191, col192]
theorem chunkSum11 : (colsChunk11.map colL1).sum = 81714958245322765603 := by decide +kernel

end Stage8Universal.D512

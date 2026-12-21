import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk16 : List Int := [col257, col258, col259, col260, col261, col262, col263, col264, col265, col266, col267, col268, col269, col270, col271, col272]
theorem chunkSum16 : (colsChunk16.map colL1).sum = 70336732380404522295 := by decide +kernel

end Stage8Universal.D512

import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk36 : List Int := [col577, col578, col579, col580, col581, col582, col583, col584, col585, col586, col587, col588, col589, col590, col591, col592]
theorem chunkSum36 : (colsChunk36.map colL1).sum = 5481328079394126623 := by decide +kernel

end Stage8Universal.D512

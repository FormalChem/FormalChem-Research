import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk22 : List Int := [col353, col354, col355, col356, col357, col358, col359, col360, col361, col362, col363, col364, col365, col366, col367, col368]
theorem chunkSum22 : (colsChunk22.map colL1).sum = 44310633880419798356 := by decide +kernel

end Stage8Universal.D512

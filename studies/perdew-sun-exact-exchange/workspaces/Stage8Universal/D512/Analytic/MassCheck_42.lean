import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk42 : List Int := [col673, col674, col675, col676, col677, col678, col679, col680, col681, col682, col683, col684, col685, col686, col687, col688]
theorem chunkSum42 : (colsChunk42.map colL1).sum = 1297291008452827083 := by decide +kernel

end Stage8Universal.D512

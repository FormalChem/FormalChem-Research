import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk49 : List Int := [col785, col786, col787, col788, col789, col790, col791, col792, col793, col794, col795, col796, col797, col798, col799, col800]
theorem chunkSum49 : (colsChunk49.map colL1).sum = 103855188838715468 := by decide +kernel

end Stage8Universal.D512

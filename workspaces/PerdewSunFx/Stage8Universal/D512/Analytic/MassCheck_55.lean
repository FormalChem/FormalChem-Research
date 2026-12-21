import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk55 : List Int := [col881, col882, col883, col884, col885, col886, col887, col888, col889, col890, col891, col892, col893, col894, col895, col896]
theorem chunkSum55 : (colsChunk55.map colL1).sum = 2983760854564185 := by decide +kernel

end Stage8Universal.D512

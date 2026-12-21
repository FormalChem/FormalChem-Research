import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk61 : List Int := [col977, col978, col979, col980, col981, col982, col983, col984, col985, col986, col987, col988, col989, col990, col991, col992]
theorem chunkSum61 : (colsChunk61.map colL1).sum = 2760805727449 := by decide +kernel

end Stage8Universal.D512

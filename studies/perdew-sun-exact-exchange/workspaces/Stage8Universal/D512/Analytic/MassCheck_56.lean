import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk56 : List Int := [col897, col898, col899, col900, col901, col902, col903, col904, col905, col906, col907, col908, col909, col910, col911, col912]
theorem chunkSum56 : (colsChunk56.map colL1).sum = 1330658201030728 := by decide +kernel

end Stage8Universal.D512

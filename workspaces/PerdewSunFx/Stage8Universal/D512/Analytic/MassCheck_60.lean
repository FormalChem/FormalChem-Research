import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk60 : List Int := [col961, col962, col963, col964, col965, col966, col967, col968, col969, col970, col971, col972, col973, col974, col975, col976]
theorem chunkSum60 : (colsChunk60.map colL1).sum = 15118461273745 := by decide +kernel

end Stage8Universal.D512

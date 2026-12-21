import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk31 : List Int := [col497, col498, col499, col500, col501, col502, col503, col504, col505, col506, col507, col508, col509, col510, col511, col512]
theorem chunkSum31 : (colsChunk31.map colL1).sum = 13673691376063817425 := by decide +kernel

end Stage8Universal.D512

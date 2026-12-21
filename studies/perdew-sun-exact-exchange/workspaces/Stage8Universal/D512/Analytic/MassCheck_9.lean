import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk9 : List Int := [col145, col146, col147, col148, col149, col150, col151, col152, col153, col154, col155, col156, col157, col158, col159, col160]
theorem chunkSum9 : (colsChunk9.map colL1).sum = 79945387903381281606 := by decide +kernel

end Stage8Universal.D512

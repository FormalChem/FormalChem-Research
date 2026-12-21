import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk25 : List Int := [col401, col402, col403, col404, col405, col406, col407, col408, col409, col410, col411, col412, col413, col414, col415, col416]
theorem chunkSum25 : (colsChunk25.map colL1).sum = 31903766967156226575 := by decide +kernel

end Stage8Universal.D512

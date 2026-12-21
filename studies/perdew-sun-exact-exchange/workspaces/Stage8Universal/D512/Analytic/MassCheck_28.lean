import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk28 : List Int := [col449, col450, col451, col452, col453, col454, col455, col456, col457, col458, col459, col460, col461, col462, col463, col464]
theorem chunkSum28 : (colsChunk28.map colL1).sum = 21566674352515249481 := by decide +kernel

end Stage8Universal.D512

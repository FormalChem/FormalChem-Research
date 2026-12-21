import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk64 : List Int := [col1025, col1026]
theorem chunkSum64 : (colsChunk64.map colL1).sum = 5469906 := by decide +kernel

end Stage8Universal.D512

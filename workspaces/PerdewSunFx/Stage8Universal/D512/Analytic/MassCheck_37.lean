import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk37 : List Int := [col593, col594, col595, col596, col597, col598, col599, col600, col601, col602, col603, col604, col605, col606, col607, col608]
theorem chunkSum37 : (colsChunk37.map colL1).sum = 4444506085431484622 := by decide +kernel

end Stage8Universal.D512

import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk51 : List Int := [col817, col818, col819, col820, col821, col822, col823, col824, col825, col826, col827, col828, col829, col830, col831, col832]
theorem chunkSum51 : (colsChunk51.map colL1).sum = 38587075837518950 := by decide +kernel

end Stage8Universal.D512

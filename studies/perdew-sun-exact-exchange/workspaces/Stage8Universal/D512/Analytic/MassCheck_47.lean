import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk47 : List Int := [col753, col754, col755, col756, col757, col758, col759, col760, col761, col762, col763, col764, col765, col766, col767, col768]
theorem chunkSum47 : (colsChunk47.map colL1).sum = 243340140124128986 := by decide +kernel

end Stage8Universal.D512

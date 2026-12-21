import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk13 : List Int := [col209, col210, col211, col212, col213, col214, col215, col216, col217, col218, col219, col220, col221, col222, col223, col224]
theorem chunkSum13 : (colsChunk13.map colL1).sum = 79352770380532836693 := by decide +kernel

end Stage8Universal.D512

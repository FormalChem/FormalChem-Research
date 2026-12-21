import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk44 : List Int := [col705, col706, col707, col708, col709, col710, col711, col712, col713, col714, col715, col716, col717, col718, col719, col720]
theorem chunkSum44 : (colsChunk44.map colL1).sum = 709453486363726245 := by decide +kernel

end Stage8Universal.D512

import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk40 : List Int := [col641, col642, col643, col644, col645, col646, col647, col648, col649, col650, col651, col652, col653, col654, col655, col656]
theorem chunkSum40 : (colsChunk40.map colL1).sum = 2212933216901616665 := by decide +kernel

end Stage8Universal.D512

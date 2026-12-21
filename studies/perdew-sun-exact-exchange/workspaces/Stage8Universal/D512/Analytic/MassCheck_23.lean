import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk23 : List Int := [col369, col370, col371, col372, col373, col374, col375, col376, col377, col378, col379, col380, col381, col382, col383, col384]
theorem chunkSum23 : (colsChunk23.map colL1).sum = 39994136802034893830 := by decide +kernel

end Stage8Universal.D512

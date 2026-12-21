import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk27 : List Int := [col433, col434, col435, col436, col437, col438, col439, col440, col441, col442, col443, col444, col445, col446, col447, col448]
theorem chunkSum27 : (colsChunk27.map colL1).sum = 24747234960228856450 := by decide +kernel

end Stage8Universal.D512

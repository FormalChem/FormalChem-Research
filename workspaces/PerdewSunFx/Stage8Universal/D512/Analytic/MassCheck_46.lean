import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk46 : List Int := [col737, col738, col739, col740, col741, col742, col743, col744, col745, col746, col747, col748, col749, col750, col751, col752]
theorem chunkSum46 : (colsChunk46.map colL1).sum = 356448105423025029 := by decide +kernel

end Stage8Universal.D512

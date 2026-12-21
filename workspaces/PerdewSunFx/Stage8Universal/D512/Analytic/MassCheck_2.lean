import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk2 : List Int := [col33, col34, col35, col36, col37, col38, col39, col40, col41, col42, col43, col44, col45, col46, col47, col48]
theorem chunkSum2 : (colsChunk2.map colL1).sum = 31571703647919668785 := by decide +kernel

end Stage8Universal.D512

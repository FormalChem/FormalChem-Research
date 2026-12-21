import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk29 : List Int := [col465, col466, col467, col468, col469, col470, col471, col472, col473, col474, col475, col476, col477, col478, col479, col480]
theorem chunkSum29 : (colsChunk29.map colL1).sum = 18661748456452142415 := by decide +kernel

end Stage8Universal.D512

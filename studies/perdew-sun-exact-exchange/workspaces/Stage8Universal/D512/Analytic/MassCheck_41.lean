import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk41 : List Int := [col657, col658, col659, col660, col661, col662, col663, col664, col665, col666, col667, col668, col669, col670, col671, col672]
theorem chunkSum41 : (colsChunk41.map colL1).sum = 1707710319916106388 := by decide +kernel

end Stage8Universal.D512

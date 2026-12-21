import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk54 : List Int := [col865, col866, col867, col868, col869, col870, col871, col872, col873, col874, col875, col876, col877, col878, col879, col880]
theorem chunkSum54 : (colsChunk54.map colL1).sum = 6190466667905400 := by decide +kernel

end Stage8Universal.D512

import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk35 : List Int := [col561, col562, col563, col564, col565, col566, col567, col568, col569, col570, col571, col572, col573, col574, col575, col576]
theorem chunkSum35 : (colsChunk35.map colL1).sum = 6694388072932133150 := by decide +kernel

end Stage8Universal.D512

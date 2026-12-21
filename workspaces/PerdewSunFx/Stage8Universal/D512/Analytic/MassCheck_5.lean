import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk5 : List Int := [col81, col82, col83, col84, col85, col86, col87, col88, col89, col90, col91, col92, col93, col94, col95, col96]
theorem chunkSum5 : (colsChunk5.map colL1).sum = 60664485997421310506 := by decide +kernel

end Stage8Universal.D512

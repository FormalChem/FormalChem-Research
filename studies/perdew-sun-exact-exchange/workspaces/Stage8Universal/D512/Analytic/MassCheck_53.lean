import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk53 : List Int := [col849, col850, col851, col852, col853, col854, col855, col856, col857, col858, col859, col860, col861, col862, col863, col864]
theorem chunkSum53 : (colsChunk53.map colL1).sum = 12027764411036914 := by decide +kernel

end Stage8Universal.D512

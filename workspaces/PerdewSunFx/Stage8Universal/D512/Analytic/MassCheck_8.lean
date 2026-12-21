import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk8 : List Int := [col129, col130, col131, col132, col133, col134, col135, col136, col137, col138, col139, col140, col141, col142, col143, col144]
theorem chunkSum8 : (colsChunk8.map colL1).sum = 77215827379450281297 := by decide +kernel

end Stage8Universal.D512

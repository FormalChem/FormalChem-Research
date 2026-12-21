import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk10 : List Int := [col161, col162, col163, col164, col165, col166, col167, col168, col169, col170, col171, col172, col173, col174, col175, col176]
theorem chunkSum10 : (colsChunk10.map colL1).sum = 81408639043225439586 := by decide +kernel

end Stage8Universal.D512

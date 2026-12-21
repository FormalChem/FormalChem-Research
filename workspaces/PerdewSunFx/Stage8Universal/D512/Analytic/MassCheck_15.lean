import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk15 : List Int := [col241, col242, col243, col244, col245, col246, col247, col248, col249, col250, col251, col252, col253, col254, col255, col256]
theorem chunkSum15 : (colsChunk15.map colL1).sum = 73897848211415211908 := by decide +kernel

end Stage8Universal.D512

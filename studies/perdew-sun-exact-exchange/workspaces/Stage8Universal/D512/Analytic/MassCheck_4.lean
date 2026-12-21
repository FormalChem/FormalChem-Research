import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk4 : List Int := [col65, col66, col67, col68, col69, col70, col71, col72, col73, col74, col75, col76, col77, col78, col79, col80]
theorem chunkSum4 : (colsChunk4.map colL1).sum = 52275524207031070025 := by decide +kernel

end Stage8Universal.D512

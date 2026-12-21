import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk14 : List Int := [col225, col226, col227, col228, col229, col230, col231, col232, col233, col234, col235, col236, col237, col238, col239, col240]
theorem chunkSum14 : (colsChunk14.map colL1).sum = 76945815289602443016 := by decide +kernel

end Stage8Universal.D512

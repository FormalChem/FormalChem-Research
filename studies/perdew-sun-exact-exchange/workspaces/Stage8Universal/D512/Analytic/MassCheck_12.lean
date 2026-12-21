import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk12 : List Int := [col193, col194, col195, col196, col197, col198, col199, col200, col201, col202, col203, col204, col205, col206, col207, col208]
theorem chunkSum12 : (colsChunk12.map colL1).sum = 80986538818719110138 := by decide +kernel

end Stage8Universal.D512

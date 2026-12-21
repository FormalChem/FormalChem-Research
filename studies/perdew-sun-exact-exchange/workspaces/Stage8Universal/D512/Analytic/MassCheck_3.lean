import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk3 : List Int := [col49, col50, col51, col52, col53, col54, col55, col56, col57, col58, col59, col60, col61, col62, col63, col64]
theorem chunkSum3 : (colsChunk3.map colL1).sum = 42530543574281964315 := by decide +kernel

end Stage8Universal.D512

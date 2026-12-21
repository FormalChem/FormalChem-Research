import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk7 : List Int := [col113, col114, col115, col116, col117, col118, col119, col120, col121, col122, col123, col124, col125, col126, col127, col128]
theorem chunkSum7 : (colsChunk7.map colL1).sum = 73129408440600251172 := by decide +kernel

end Stage8Universal.D512

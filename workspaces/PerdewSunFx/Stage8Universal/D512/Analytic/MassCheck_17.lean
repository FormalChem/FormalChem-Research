import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk17 : List Int := [col273, col274, col275, col276, col277, col278, col279, col280, col281, col282, col283, col284, col285, col286, col287, col288]
theorem chunkSum17 : (colsChunk17.map colL1).sum = 66383720364014670110 := by decide +kernel

end Stage8Universal.D512

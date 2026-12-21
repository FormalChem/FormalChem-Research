import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk33 : List Int := [col529, col530, col531, col532, col533, col534, col535, col536, col537, col538, col539, col540, col541, col542, col543, col544]
theorem chunkSum33 : (colsChunk33.map colL1).sum = 9723052837680935997 := by decide +kernel

end Stage8Universal.D512

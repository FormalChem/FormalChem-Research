import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk24 : List Int := [col385, col386, col387, col388, col389, col390, col391, col392, col393, col394, col395, col396, col397, col398, col399, col400]
theorem chunkSum24 : (colsChunk24.map colL1).sum = 35845944503672653720 := by decide +kernel

end Stage8Universal.D512

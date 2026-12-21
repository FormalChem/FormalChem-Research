import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk21 : List Int := [col337, col338, col339, col340, col341, col342, col343, col344, col345, col346, col347, col348, col349, col350, col351, col352]
theorem chunkSum21 : (colsChunk21.map colL1).sum = 48748449315911739882 := by decide +kernel

end Stage8Universal.D512

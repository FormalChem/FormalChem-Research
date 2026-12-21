import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk1 : List Int := [col17, col18, col19, col20, col21, col22, col23, col24, col25, col26, col27, col28, col29, col30, col31, col32]
theorem chunkSum1 : (colsChunk1.map colL1).sum = 19607801152401480037 := by decide +kernel

end Stage8Universal.D512

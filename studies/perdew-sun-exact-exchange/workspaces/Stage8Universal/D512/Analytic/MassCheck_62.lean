import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk62 : List Int := [col993, col994, col995, col996, col997, col998, col999, col1000, col1001, col1002, col1003, col1004, col1005, col1006, col1007, col1008]
theorem chunkSum62 : (colsChunk62.map colL1).sum = 315577275698 := by decide +kernel

end Stage8Universal.D512

import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk6 : List Int := [col97, col98, col99, col100, col101, col102, col103, col104, col105, col106, col107, col108, col109, col110, col111, col112]
theorem chunkSum6 : (colsChunk6.map colL1).sum = 67621576626832208467 := by decide +kernel

end Stage8Universal.D512

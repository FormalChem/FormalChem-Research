import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk45 : List Int := [col721, col722, col723, col724, col725, col726, col727, col728, col729, col730, col731, col732, col733, col734, col735, col736]
theorem chunkSum45 : (colsChunk45.map colL1).sum = 508792093230843883 := by decide +kernel

end Stage8Universal.D512

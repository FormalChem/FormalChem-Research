import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk59 : List Int := [col945, col946, col947, col948, col949, col950, col951, col952, col953, col954, col955, col956, col957, col958, col959, col960]
theorem chunkSum59 : (colsChunk59.map colL1).sum = 60320880446689 := by decide +kernel

end Stage8Universal.D512

import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk63 : List Int := [col1009, col1010, col1011, col1012, col1013, col1014, col1015, col1016, col1017, col1018, col1019, col1020, col1021, col1022, col1023, col1024]
theorem chunkSum63 : (colsChunk63.map colL1).sum = 20197145360 := by decide +kernel

end Stage8Universal.D512

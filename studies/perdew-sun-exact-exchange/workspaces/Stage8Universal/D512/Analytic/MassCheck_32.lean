import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk32 : List Int := [col513, col514, col515, col516, col517, col518, col519, col520, col521, col522, col523, col524, col525, col526, col527, col528]
theorem chunkSum32 : (colsChunk32.map colL1).sum = 11574830697428669711 := by decide +kernel

end Stage8Universal.D512

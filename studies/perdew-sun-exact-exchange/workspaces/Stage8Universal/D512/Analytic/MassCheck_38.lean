import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk38 : List Int := [col609, col610, col611, col612, col613, col614, col615, col616, col617, col618, col619, col620, col621, col622, col623, col624]
theorem chunkSum38 : (colsChunk38.map colL1).sum = 3565491245868217940 := by decide +kernel

end Stage8Universal.D512

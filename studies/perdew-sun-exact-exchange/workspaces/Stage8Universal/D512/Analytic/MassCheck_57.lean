import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk57 : List Int := [col913, col914, col915, col916, col917, col918, col919, col920, col921, col922, col923, col924, col925, col926, col927, col928]
theorem chunkSum57 : (colsChunk57.map colL1).sum = 540107475769073 := by decide +kernel

end Stage8Universal.D512

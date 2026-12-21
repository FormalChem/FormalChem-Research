import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk52 : List Int := [col833, col834, col835, col836, col837, col838, col839, col840, col841, col842, col843, col844, col845, col846, col847, col848]
theorem chunkSum52 : (colsChunk52.map colL1).sum = 22083255967766855 := by decide +kernel

end Stage8Universal.D512

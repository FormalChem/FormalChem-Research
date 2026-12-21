import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk0 : List Int := [col1, col2, col3, col4, col5, col6, col7, col8, col9, col10, col11, col12, col13, col14, col15, col16]
theorem chunkSum0 : (colsChunk0.map colL1).sum = 6799015146117069339 := by decide +kernel

end Stage8Universal.D512

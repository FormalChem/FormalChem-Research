import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk19 : List Int := [col305, col306, col307, col308, col309, col310, col311, col312, col313, col314, col315, col316, col317, col318, col319, col320]
theorem chunkSum19 : (colsChunk19.map colL1).sum = 57743435395545932756 := by decide +kernel

end Stage8Universal.D512

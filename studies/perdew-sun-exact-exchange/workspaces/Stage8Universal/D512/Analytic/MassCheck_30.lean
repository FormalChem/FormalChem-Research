import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk30 : List Int := [col481, col482, col483, col484, col485, col486, col487, col488, col489, col490, col491, col492, col493, col494, col495, col496]
theorem chunkSum30 : (colsChunk30.map colL1).sum = 16032572604290235954 := by decide +kernel

end Stage8Universal.D512

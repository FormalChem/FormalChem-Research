import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk39 : List Int := [col625, col626, col627, col628, col629, col630, col631, col632, col633, col634, col635, col636, col637, col638, col639, col640]
theorem chunkSum39 : (colsChunk39.map colL1).sum = 2827095059059311504 := by decide +kernel

end Stage8Universal.D512

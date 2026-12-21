import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk18 : List Int := [col289, col290, col291, col292, col293, col294, col295, col296, col297, col298, col299, col300, col301, col302, col303, col304]
theorem chunkSum18 : (colsChunk18.map colL1).sum = 62151970215970822575 := by decide +kernel

end Stage8Universal.D512

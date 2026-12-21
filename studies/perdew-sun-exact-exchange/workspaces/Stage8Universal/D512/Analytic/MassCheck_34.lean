import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk34 : List Int := [col545, col546, col547, col548, col549, col550, col551, col552, col553, col554, col555, col556, col557, col558, col559, col560]
theorem chunkSum34 : (colsChunk34.map colL1).sum = 8102051800390474443 := by decide +kernel

end Stage8Universal.D512

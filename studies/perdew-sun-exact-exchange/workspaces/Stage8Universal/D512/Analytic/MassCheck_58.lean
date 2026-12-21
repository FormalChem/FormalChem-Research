import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk58 : List Int := [col929, col930, col931, col932, col933, col934, col935, col936, col937, col938, col939, col940, col941, col942, col943, col944]
theorem chunkSum58 : (colsChunk58.map colL1).sum = 194878612742597 := by decide +kernel

end Stage8Universal.D512

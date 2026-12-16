import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem origin : checkE coefficients 0 340282366920938463463374607431768211 132 = true := by decide +kernel

end Stage7C.Adaptive

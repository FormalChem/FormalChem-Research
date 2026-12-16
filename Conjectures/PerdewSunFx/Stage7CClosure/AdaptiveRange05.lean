import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem mid20 : checkE coefficients 37549818907358638504719924555488190365 40013463243866232980194756713294192216 760 = true := by decide +kernel

theorem mid21 : checkE coefficients 40013463243866232980194756713294192216 42633637469157459148862741190518807445 760 = true := by decide +kernel

theorem mid22 : checkE coefficients 42633637469157459148862741190518807445 45453897726198197134047189936913302381 760 = true := by decide +kernel

theorem mid23 : checkE coefficients 45453897726198197134047189936913302381 48578030136899333167104432207744366331 760 = true := by decide +kernel

end Stage7C.Adaptive

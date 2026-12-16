import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem mid0 : checkE coefficients 0 4459740700865819502150987605000754179 760 = true := by decide +kernel

theorem mid1 : checkE coefficients 4459740700865819502150987605000754179 6550775845594986360133424567668969838 760 = true := by decide +kernel

theorem mid2 : checkE coefficients 6550775845594986360133424567668969838 8247083444695864600498346985716334372 760 = true := by decide +kernel

theorem mid3 : checkE coefficients 8247083444695864600498346985716334372 9806937814661446517014456186183559854 760 = true := by decide +kernel

end Stage7C.Adaptive

import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem gauss0 : checkE coefficients 0 1701411834604692317316873037158841058 230 = true := by decide +kernel

theorem gauss1 : checkE coefficients 12930729942995661611608235082407192035 14291859410679415465461733512134264882 710 = true := by decide +kernel

theorem gauss2 : checkE coefficients 13611294676837538538534984297270728458 14291859410679415465461733512134264882 400 = true := by decide +kernel

theorem gauss3 : checkE coefficients 14291859410679415465461733512134264881 14972424144521292392388482726997801305 400 = true := by decide +kernel

theorem screen : checkY 12930729942995661611608235082407192035 14972424144521292392388482726997801305 160 = true := by decide +kernel

end Stage7C.Adaptive

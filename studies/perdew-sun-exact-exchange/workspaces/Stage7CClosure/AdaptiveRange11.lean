import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem long17 : checkE coefficients 108717834254671392507303943452197921182 116299325389669901473267929705777716933 145 = true := by decide +kernel

theorem long18 : checkE coefficients 116299325389669901473267929705777716933 125739438812790576326668868065149830656 145 = true := by decide +kernel

theorem long19 : checkE coefficients 125739438812790576326668868065149830656 138513298584635685306620487453530977546 145 = true := by decide +kernel

theorem long20 : checkE coefficients 138513298584635685306620487453530977546 157205689564336676981590581388972868937 145 = true := by decide +kernel

end Stage7C.Adaptive

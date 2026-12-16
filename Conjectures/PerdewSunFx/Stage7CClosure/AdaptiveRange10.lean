import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem long13 : checkE coefficients 87240912666456361385813055104141870516 91748973463424954149775841903397935782 145 = true := by decide +kernel

theorem long14 : checkE coefficients 91748973463424954149775841903397935782 96725603079643679177927695537087545874 145 = true := by decide +kernel

theorem long15 : checkE coefficients 96725603079643679177927695537087545874 102309636720816279363361672845042862224 145 = true := by decide +kernel

theorem long16 : checkE coefficients 102309636720816279363361672845042862224 108717834254671392507303943452197921182 145 = true := by decide +kernel

end Stage7C.Adaptive

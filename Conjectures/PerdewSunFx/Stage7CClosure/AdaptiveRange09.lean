import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem long9 : checkE coefficients 73351607295844416122628493752599387429 76236861484967053354334447049013350094 145 = true := by decide +kernel

theorem long10 : checkE coefficients 76236861484967053354334447049013350094 79498127689537327588167429286639416633 145 = true := by decide +kernel

theorem long11 : checkE coefficients 79498127689537327588167429286639416633 83160927087074309208887193561034969661 145 = true := by decide +kernel

theorem long12 : checkE coefficients 83160927087074309208887193561034969661 87240912666456361385813055104141870516 145 = true := by decide +kernel

end Stage7C.Adaptive

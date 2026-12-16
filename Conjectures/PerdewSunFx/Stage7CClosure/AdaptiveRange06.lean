import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem mid24 : checkE coefficients 48578030136899333167104432207744366331 52086001057487287786948361035758464822 760 = true := by decide +kernel

theorem mid25 : checkE coefficients 52086001057487287786948361035758464822 56168368613437786533118466201117388055 760 = true := by decide +kernel

theorem mid26 : checkE coefficients 56168368613437786533118466201117388055 57848002376559538788773683263400595947 760 = true := by decide +kernel

theorem long0 : checkE coefficients 57848002376559538788773683263400595947 58999858188586915487597206309557131343 145 = true := by decide +kernel

end Stage7C.Adaptive

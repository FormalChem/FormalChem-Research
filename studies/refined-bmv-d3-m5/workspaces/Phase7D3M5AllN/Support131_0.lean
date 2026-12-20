import RateSupport
import Rates131_0

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes131_0 : Axes := ⟨0xff803ff00ffe03ffc0fff81ffe0,0x3f80fe03f83fe0ffffffefff3ff8ffc3fe0⟩

theorem support131_0 : axes131_0.check .first .r131 = true := by
  decide +kernel

theorem contains131_0 : axes131_0.checkStages rates131_0 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

import RateSupport
import Rates131_1

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes131_1 : Axes := ⟨0xff803ff00ffe03ffc0fff81ffe0,0x3f80fe03f83fe0ffffffefff3ff8ffc3fe0⟩

theorem support131_1 : axes131_1.check .second .r131 = true := by
  decide +kernel

theorem contains131_1 : axes131_1.checkStages rates131_1 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

import RateSupport
import Rates113_1

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes113_1 : Axes := ⟨0xff803ff00ffe03ffc0fff81ffe0,0x3f83fe0ff03f80ffffffefff3ff8ffc3fe0⟩

theorem support113_1 : axes113_1.check .second .r113 = true := by
  decide +kernel

theorem contains113_1 : axes113_1.checkStages rates113_1 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

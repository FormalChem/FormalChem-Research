import RateSupport
import Rates311_1

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes311_1 : Axes := ⟨0xff803ff00ffe000000000007f80,0x3f80fe03f83fe0ffffffefff3ff8ffc3fe0⟩

theorem support311_1 : axes311_1.check .second .r311 = true := by
  decide +kernel

theorem contains311_1 : axes311_1.checkStages rates311_1 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

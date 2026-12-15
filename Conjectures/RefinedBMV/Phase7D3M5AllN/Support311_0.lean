import RateSupport
import Rates311_0

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes311_0 : Axes := ⟨0xff803ff00ffe000000000007f80,0x3f80fe03f83fe0ffffffefff3ff8ffc3fe0⟩

theorem support311_0 : axes311_0.check .first .r311 = true := by
  decide +kernel

theorem contains311_0 : axes311_0.checkStages rates311_0 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

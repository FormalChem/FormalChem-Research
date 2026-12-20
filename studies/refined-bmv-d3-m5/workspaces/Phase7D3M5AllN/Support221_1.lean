import RateSupport
import Rates221_1

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes221_1 : Axes := ⟨0xff803ff00ffe03ffc000000ffc0,0x3f80fe03f83fe0ffffffefff3ff8ffc3fe0⟩

theorem support221_1 : axes221_1.check .second .r221 = true := by
  decide +kernel

theorem contains221_1 : axes221_1.checkStages rates221_1 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

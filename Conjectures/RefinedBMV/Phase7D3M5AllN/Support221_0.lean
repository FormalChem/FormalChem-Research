import RateSupport
import Rates221_0

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes221_0 : Axes := ⟨0xff803ff00ffe03ffc000000ffc0,0x3f80fe03f83fe0ffffffefff3ff8ffc3fe0⟩

theorem support221_0 : axes221_0.check .first .r221 = true := by
  decide +kernel

theorem contains221_0 : axes221_0.checkStages rates221_0 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

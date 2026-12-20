import RateSupport
import Rates212_1

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes212_1 : Axes := ⟨0xff803ff00ffe03ffc000000ffc0,0x3f80fe0ff83fc0ffffffefff3ff8ffc3fe0⟩

theorem support212_1 : axes212_1.check .second .r212 = true := by
  decide +kernel

theorem contains212_1 : axes212_1.checkStages rates212_1 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

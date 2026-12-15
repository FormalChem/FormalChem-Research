import RateSupport
import Rates212_0

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes212_0 : Axes := ⟨0xff803ff00ffe03ffc000000ffc0,0x3f80fe0ff83fc0ffffffefff3ff8ffc3fe0⟩

theorem support212_0 : axes212_0.check .first .r212 = true := by
  decide +kernel

theorem contains212_0 : axes212_0.checkStages rates212_0 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

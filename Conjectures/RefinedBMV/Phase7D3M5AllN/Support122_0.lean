import RateSupport
import Rates122_0

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes122_0 : Axes := ⟨0xff803ff00ffe03ffc0fff81ffe0,0x3f80fe0ff83fc0ffffffefff3ff8ffc3fe0⟩

theorem support122_0 : axes122_0.check .first .r122 = true := by
  decide +kernel

theorem contains122_0 : axes122_0.checkStages rates122_0 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

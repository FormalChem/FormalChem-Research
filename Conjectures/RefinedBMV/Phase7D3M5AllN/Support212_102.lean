import RateSupport
import Rates212_102

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes212_102 : Axes := ⟨0xfffc3fff0fffc3fff000000fff0,0xffc3ff8fff3ffcfffffffffffffffffffff⟩

theorem support212_102 : axes212_102.check .c102 .r212 = true := by
  decide +kernel

theorem contains212_102 : axes212_102.checkStages rates212_102 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

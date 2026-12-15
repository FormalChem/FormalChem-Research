import RateSupport
import Rates221_102

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes221_102 : Axes := ⟨0xfffc3fff0fffc3fff000000fff0,0xffc3ff8fff3ffefffffffffffffffffffff⟩

theorem support221_102 : axes221_102.check .c102 .r221 = true := by
  decide +kernel

theorem contains221_102 : axes221_102.checkStages rates221_102 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

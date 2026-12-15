import RateSupport
import Rates311_102

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes311_102 : Axes := ⟨0xfffc3fff0fffc00000000007ff0,0xffc3ff8fff3ffefffffffffffffffffffff⟩

theorem support311_102 : axes311_102.check .c102 .r311 = true := by
  decide +kernel

theorem contains311_102 : axes311_102.checkStages rates311_102 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

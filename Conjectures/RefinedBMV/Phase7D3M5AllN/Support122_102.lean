import RateSupport
import Rates122_102

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes122_102 : Axes := ⟨0xfffc3fff0fffc3fff0fffc1fff0,0xffc3ff8fff3ffcfffffffffffffffffffff⟩

theorem support122_102 : axes122_102.check .c102 .r122 = true := by
  decide +kernel

theorem contains122_102 : axes122_102.checkStages rates122_102 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

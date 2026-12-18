import RateSupport
import Rates113_102

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes113_102 : Axes := ⟨0xfffc3fff0fffc3fff0fffc1fff0,0xffc3ff8ffe3ff8fffffffffffffffffffff⟩

theorem support113_102 : axes113_102.check .c102 .r113 = true := by
  decide +kernel

theorem contains113_102 : axes113_102.checkStages rates113_102 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

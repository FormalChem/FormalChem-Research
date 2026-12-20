import RateSupport
import Rates131_102

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes131_102 : Axes := ⟨0xfffc3fff0fffc3fff0fffc1fff0,0xffc3ff8fff3ffefffffffffffffffffffff⟩

theorem support131_102 : axes131_102.check .c102 .r131 = true := by
  decide +kernel

theorem contains131_102 : axes131_102.checkStages rates131_102 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

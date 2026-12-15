import RateSupport
import Rates131_120

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes131_120 : Axes := ⟨0xfffc3fff0fffc3fff0fffc1fff0,0x1ff83ff1ffc7ff1ffc7ff⟩

theorem support131_120 : axes131_120.check .c120 .r131 = true := by
  decide +kernel

theorem contains131_120 : axes131_120.checkStages rates131_120 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

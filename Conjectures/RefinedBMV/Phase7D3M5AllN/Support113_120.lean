import RateSupport
import Rates113_120

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes113_120 : Axes := ⟨0xfffc3fff0fffc3fff0fffc1fff0,0x7fe00000000fff7ffdfff⟩

theorem support113_120 : axes113_120.check .c120 .r113 = true := by
  decide +kernel

theorem contains113_120 : axes113_120.checkStages rates113_120 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

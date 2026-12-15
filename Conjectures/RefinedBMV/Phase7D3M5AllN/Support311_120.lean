import RateSupport
import Rates311_120

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes311_120 : Axes := ⟨0xfffc3fff0fffc00000000007ff0,0x7ff83ff1ffcfff7ffdfff⟩

theorem support311_120 : axes311_120.check .c120 .r311 = true := by
  decide +kernel

theorem contains311_120 : axes311_120.checkStages rates311_120 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

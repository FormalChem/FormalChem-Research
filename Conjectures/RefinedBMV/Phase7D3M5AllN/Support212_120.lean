import RateSupport
import Rates212_120

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes212_120 : Axes := ⟨0xfffc3fff0fffc3fff000000fff0,0x7ff00001ffcfff7ffdfff⟩

theorem support212_120 : axes212_120.check .c120 .r212 = true := by
  decide +kernel

theorem contains212_120 : axes212_120.checkStages rates212_120 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

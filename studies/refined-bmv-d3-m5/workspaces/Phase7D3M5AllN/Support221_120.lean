import RateSupport
import Rates221_120

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes221_120 : Axes := ⟨0xfffc3fff0fffc3fff000000fff0,0x3ff83ff1ffcfff3ffcfff⟩

theorem support221_120 : axes221_120.check .c120 .r221 = true := by
  decide +kernel

theorem contains221_120 : axes221_120.checkStages rates221_120 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

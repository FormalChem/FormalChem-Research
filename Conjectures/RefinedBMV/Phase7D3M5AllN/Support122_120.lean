import RateSupport
import Rates122_120

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes122_120 : Axes := ⟨0xfffc3fff0fffc3fff0fffc1fff0,0x3ff00001ffcfff3ffcfff⟩

theorem support122_120 : axes122_120.check .c120 .r122 = true := by
  decide +kernel

theorem contains122_120 : axes122_120.checkStages rates122_120 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

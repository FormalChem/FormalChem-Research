import RateSupport
import Rates122_210

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes122_210 : Axes := ⟨0x7fc01ff007fc01ff007fc00ff0,0x7f000007fc1ff07fc1ff⟩

theorem support122_210 : axes122_210.check .c210 .r122 = true := by
  decide +kernel

theorem contains122_210 : axes122_210.checkStages rates122_210 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

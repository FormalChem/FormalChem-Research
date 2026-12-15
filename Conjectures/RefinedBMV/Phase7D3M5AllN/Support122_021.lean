import RateSupport
import Rates122_021

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes122_021 : Axes := ⟨0x7fc01ff007fc01ff007fc00ff0,0x7f000007fc1ff07fc1ff⟩

theorem support122_021 : axes122_021.check .c021 .r122 = true := by
  decide +kernel

theorem contains122_021 : axes122_021.checkStages rates122_021 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

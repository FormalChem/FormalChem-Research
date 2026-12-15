import RateSupport
import Rates212_021

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes212_021 : Axes := ⟨0x7fc01ff007fc01ff00000007f0,0x7f000007fc1ff07fc1ff⟩

theorem support212_021 : axes212_021.check .c021 .r212 = true := by
  decide +kernel

theorem contains212_021 : axes212_021.checkStages rates212_021 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

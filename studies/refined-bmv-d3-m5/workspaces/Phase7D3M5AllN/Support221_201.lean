import RateSupport
import Rates221_201

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes221_201 : Axes := ⟨0x7fc01ff007fc01ff00000007f0,0x7f81ff07fc1ff07fc1ff⟩

theorem support221_201 : axes221_201.check .c201 .r221 = true := by
  decide +kernel

theorem contains221_201 : axes221_201.checkStages rates221_201 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

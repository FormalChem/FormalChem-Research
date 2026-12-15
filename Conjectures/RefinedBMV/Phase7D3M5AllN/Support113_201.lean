import RateSupport
import Rates113_201

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes113_201 : Axes := ⟨0x7fc01ff007fc01ff007fc00ff0,0x7e000000001ff07fc1ff⟩

theorem support113_201 : axes113_201.check .c201 .r113 = true := by
  decide +kernel

theorem contains113_201 : axes113_201.checkStages rates113_201 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

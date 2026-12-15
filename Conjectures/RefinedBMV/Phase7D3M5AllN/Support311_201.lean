import RateSupport
import Rates311_201

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes311_201 : Axes := ⟨0x7fc01ff007fc000000000003f0,0x7f81ff07fc1ff07fc1ff⟩

theorem support311_201 : axes311_201.check .c201 .r311 = true := by
  decide +kernel

theorem contains311_201 : axes311_201.checkStages rates311_201 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

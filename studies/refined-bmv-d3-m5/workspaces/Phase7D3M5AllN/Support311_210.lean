import RateSupport
import Rates311_210

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes311_210 : Axes := ⟨0x7fc01ff007fc000000000003f0,0x7f81ff07fc1ff07fc1ff⟩

theorem support311_210 : axes311_210.check .c210 .r311 = true := by
  decide +kernel

theorem contains311_210 : axes311_210.checkStages rates311_210 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

import RateSupport
import Rates311_021

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes311_021 : Axes := ⟨0x7fc01ff007fc000000000003f0,0x7f81ff07fc1ff07fc1ff⟩

theorem support311_021 : axes311_021.check .c021 .r311 = true := by
  decide +kernel

theorem contains311_021 : axes311_021.checkStages rates311_021 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

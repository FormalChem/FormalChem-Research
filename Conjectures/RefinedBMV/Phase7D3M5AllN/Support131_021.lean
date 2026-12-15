import RateSupport
import Rates131_021

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes131_021 : Axes := ⟨0x7fc01ff007fc01ff007fc00ff0,0x7f81ff07fc1ff07fc1ff⟩

theorem support131_021 : axes131_021.check .c021 .r131 = true := by
  decide +kernel

theorem contains131_021 : axes131_021.checkStages rates131_021 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

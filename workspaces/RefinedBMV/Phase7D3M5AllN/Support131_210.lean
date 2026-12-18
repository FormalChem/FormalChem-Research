import RateSupport
import Rates131_210

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

def axes131_210 : Axes := ⟨0x7fc01ff007fc01ff007fc00ff0,0x7f81ff07fc1ff07fc1ff⟩

theorem support131_210 : axes131_210.check .c210 .r131 = true := by
  decide +kernel

theorem contains131_210 : axes131_210.checkStages rates131_210 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Code

import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem long21 : checkE coefficients 157205689564336676981590581388972868937 185866652482986560943720234449128410084 145 = true := by decide +kernel

theorem long22 : checkE coefficients 185866652482986560943720234449128410084 225364928223334493090231442006770905228 145 = true := by decide +kernel

theorem long23 : checkE coefficients 225364928223334493090231442006770905228 278563992903020170591168501383438683871 145 = true := by decide +kernel

theorem long24 : checkE coefficients 278563992903020170591168501383438683871 367875523772190442527156190973802863954 145 = true := by decide +kernel

end Stage7C.Adaptive

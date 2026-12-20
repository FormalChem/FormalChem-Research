import Tail311_210Data

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_210

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

open Code

noncomputable def pieces : Stream := sliceWords table

theorem packed_eq : totalRaw pieces = (run radix (Symbolic.row .c210 .r311)).raw := by
  decide +kernel

theorem size_ok : (small table && weight table < 2^39) = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R311_210

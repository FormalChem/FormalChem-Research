import Tail122_120Data

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

open Code

noncomputable def pieces : Stream := sliceWords table

theorem packed_eq : totalRaw pieces = (run radix (Symbolic.row .c120 .r122)).raw := by
  decide +kernel

theorem size_ok : (small table && weight table < 2^39) = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R122_120

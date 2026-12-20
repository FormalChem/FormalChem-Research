import Tail131_210Identity

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_210

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem pieces_eq : fragments table = pieces :=
  fragments_join 3 (by decide +kernel) <|
  fragments_join 3 (by decide +kernel) <|
  fragments_join 3 (by decide +kernel) <|
  fragments_join 3 (by decide +kernel) <|
  fragments_join 3 (by decide +kernel) <|
  fragments_join 3 (by decide +kernel) <|
  by decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R131_210

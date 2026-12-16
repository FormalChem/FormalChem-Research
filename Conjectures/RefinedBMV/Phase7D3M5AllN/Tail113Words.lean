import Tail113Identity

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem pieces_eq : fragments table = pieces :=
  fragments_join 4 (by decide +kernel) <|
  fragments_join 4 (by decide +kernel) <|
  fragments_join 4 (by decide +kernel) <|
  fragments_join 4 (by decide +kernel) (by decide +kernel)

end RefinedBMV.Phase7H.Newton.Sweep.R113

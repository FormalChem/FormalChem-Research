import Tail113Y3_2Part0
import Tail113Y3_2Part1
import Tail113Y3_2Part2

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem col3_2 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 44 64 :=
  (Range.join col3_2Part0 (Range.join col3_2Part1 col3_2Part2))

end RefinedBMV.Phase7H.Newton.Sweep.R113

import Tail113Y2_3Part0
import Tail113Y2_3Part1
import Tail113Y2_3Part2

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem col2_3 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 64 83 :=
  (Range.join col2_3Part0 (Range.join col2_3Part1 col2_3Part2))

end RefinedBMV.Phase7H.Newton.Sweep.R113

import Tail113X2

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece2_82 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

theorem col2_3Part2 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 82 83 :=
  piece2_82

end RefinedBMV.Phase7H.Newton.Sweep.R113

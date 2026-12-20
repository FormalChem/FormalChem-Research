import Tail113X3

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece3_62 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 62 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

theorem col3_2Part2 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 62 64 :=
  piece3_62

end RefinedBMV.Phase7H.Newton.Sweep.R113

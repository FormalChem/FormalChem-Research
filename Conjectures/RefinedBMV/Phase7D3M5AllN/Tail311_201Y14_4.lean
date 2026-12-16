import Tail311_201X14

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_201

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece14_4 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_14 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_24 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 24 33 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

theorem col14_4 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 4 33 :=
  (Range.join piece14_4 (Range.join piece14_14 piece14_24))

end RefinedBMV.Phase7H.Newton.Sweep.R311_201

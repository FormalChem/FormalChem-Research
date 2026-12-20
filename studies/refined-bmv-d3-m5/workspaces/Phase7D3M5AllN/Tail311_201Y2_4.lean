import Tail311_201X2

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_201

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece2_4 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_14 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_24 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 24 33 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

theorem col2_4 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 4 33 :=
  (Range.join piece2_4 (Range.join piece2_14 piece2_24))

end RefinedBMV.Phase7H.Newton.Sweep.R311_201

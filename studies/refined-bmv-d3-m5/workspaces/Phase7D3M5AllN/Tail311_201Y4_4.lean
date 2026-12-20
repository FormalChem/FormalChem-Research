import Tail311_201X4

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_201

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece4_4 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_14 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_24 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 24 33 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

theorem col4_4 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 4 33 :=
  (Range.join piece4_4 (Range.join piece4_14 piece4_24))

end RefinedBMV.Phase7H.Newton.Sweep.R311_201

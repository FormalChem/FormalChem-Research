import Tail311_021X9

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_021

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece9_4 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_14 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_24 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 24 33 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

theorem col9_4 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 4 33 :=
  (Range.join piece9_4 (Range.join piece9_14 piece9_24))

end RefinedBMV.Phase7H.Newton.Sweep.R311_021

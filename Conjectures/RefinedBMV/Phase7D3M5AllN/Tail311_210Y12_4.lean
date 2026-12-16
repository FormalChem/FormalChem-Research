import Tail311_210X12

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_210

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece12_4 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_14 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_24 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 24 33 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

theorem col12_4 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 4 33 :=
  (Range.join piece12_4 (Range.join piece12_14 piece12_24))

end RefinedBMV.Phase7H.Newton.Sweep.R311_210

import Tail311_120X12

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece12_34 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 34 40 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_40 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 40 46 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_46 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 46 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_52 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 52 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

theorem col12_34 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 34 53 :=
  (Range.join (Range.join piece12_34 piece12_40) (Range.join piece12_46 piece12_52))

end RefinedBMV.Phase7H.Newton.Sweep.R311_120

import Tail212_021X12

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_021

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece12_4 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_14 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_24 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_34 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 34 43 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

theorem col12_4 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 4 43 :=
  (Range.join (Range.join piece12_4 piece12_14) (Range.join piece12_24 piece12_34))

end RefinedBMV.Phase7H.Newton.Sweep.R212_021

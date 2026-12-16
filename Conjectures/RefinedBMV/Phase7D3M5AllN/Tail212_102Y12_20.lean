import Tail212_102X12

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece12_20 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 20 23 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_23 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 23 26 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_26 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 26 29 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_29 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 29 32 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_32 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 32 35 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_35 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 35 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

theorem col12_20 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 20 36 :=
  (Range.join (Range.join piece12_20 (Range.join piece12_23 piece12_26)) (Range.join piece12_29 (Range.join piece12_32 piece12_35)))

end RefinedBMV.Phase7H.Newton.Sweep.R212_102

import Tail113X12

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece12_24 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 24 27 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_27 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 27 30 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_30 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 30 33 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_33 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 33 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_36 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_39 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_42 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 42 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

theorem col12_1 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 24 44 :=
  (Range.join (Range.join piece12_24 (Range.join piece12_27 piece12_30)) (Range.join (Range.join piece12_33 piece12_36) (Range.join piece12_39 piece12_42)))

end RefinedBMV.Phase7H.Newton.Sweep.R113

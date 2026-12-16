import Tail113X10

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece10_24 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 24 27 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_27 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 27 30 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_30 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 30 33 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_33 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 33 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_36 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_39 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_42 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 42 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

theorem col10_1 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 24 44 :=
  (Range.join (Range.join piece10_24 (Range.join piece10_27 piece10_30)) (Range.join (Range.join piece10_33 piece10_36) (Range.join piece10_39 piece10_42)))

end RefinedBMV.Phase7H.Newton.Sweep.R113

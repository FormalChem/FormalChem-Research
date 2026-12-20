import Tail113X16

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece16_24 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 24 27 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_27 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 27 30 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_30 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 30 33 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_33 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 33 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_36 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_39 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_42 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 42 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

theorem col16_1 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 24 44 :=
  (Range.join (Range.join piece16_24 (Range.join piece16_27 piece16_30)) (Range.join (Range.join piece16_33 piece16_36) (Range.join piece16_39 piece16_42)))

end RefinedBMV.Phase7H.Newton.Sweep.R113

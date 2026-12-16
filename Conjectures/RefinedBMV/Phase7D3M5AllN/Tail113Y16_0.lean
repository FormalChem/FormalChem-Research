import Tail113X16

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece16_4 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 4 7 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_7 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 7 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_10 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 10 13 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_13 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 13 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_16 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 16 19 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_19 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 19 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_22 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 22 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

theorem col16_0 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 4 24 :=
  (Range.join (Range.join piece16_4 (Range.join piece16_7 piece16_10)) (Range.join (Range.join piece16_13 piece16_16) (Range.join piece16_19 piece16_22)))

end RefinedBMV.Phase7H.Newton.Sweep.R113

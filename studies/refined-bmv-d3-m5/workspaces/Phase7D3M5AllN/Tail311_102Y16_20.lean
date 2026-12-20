import Tail311_102X16

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece16_20 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 20 23 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_23 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 23 26 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_26 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 26 29 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_29 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 29 32 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_32 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 32 35 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_35 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 35 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

theorem col16_20 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 20 36 :=
  (Range.join (Range.join piece16_20 (Range.join piece16_23 piece16_26)) (Range.join piece16_29 (Range.join piece16_32 piece16_35)))

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
